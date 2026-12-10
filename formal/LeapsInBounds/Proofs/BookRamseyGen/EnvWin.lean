module

public import LeapsInBounds.Proofs.BookRamseyGen.EnvTree
public import LeapsInBounds.Proofs.DegreeWindowDiv

/-!
# Book Ramsey cells: the degree window for the envelope search

Every red degree is at most `hiW` (`2m + n - 1`, one less when `m ∤ 2m + n - 1`) and every blue degree at most
`biW` (the same with `m` and `n` swapped); see `DegreeWindowDiv` (ChatGPT (GPT-6.2)).

`histAccW` is `histAcc` with this window: a degree outside `[N - 1 - biW, hiW]` needs neither the budget bound nor
a place in `vals`. `upper_of_goodEW` is `upper_of_goodE` with the windowed check `histWinW`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- The largest red degree: `2m + n - 1`, or one less when `m ∤ 2m + n - 1`. -/
def hiW : ℕ := if Cell.m ∣ 2 * Cell.m + Cell.n - 1 then 2 * Cell.m + Cell.n - 1 else 2 * Cell.m + Cell.n - 2

/-- The largest blue degree: `2n + m - 1`, or one less when `n ∤ 2n + m - 1`. -/
def biW : ℕ := if Cell.n ∣ 2 * Cell.n + Cell.m - 1 then 2 * Cell.n + Cell.m - 1 else 2 * Cell.n + Cell.m - 2

section Window
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include red blue in
/-- The window `N - 1 - biW ≤ d ≤ hiW` (`DegreeWindowDiv`). -/
theorem degree_win (v : Fin Cell.N) : Cell.N ≤ G.degree v + 1 + biW ∧ G.degree v ≤ hiW := by
  have hm : 1 ≤ Cell.m := Cell.m_pos
  have hn : 1 ≤ Cell.n := Cell.n_pos
  have red' : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜᶜ Cell.m := by rw [compl_compl]; exact red
  have dc := G.degree_compl v
  rw [Fintype.card_fin] at dc
  have lt := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at lt
  constructor
  · have hb : Gᶜ.degree v ≤ biW := by
      unfold biW
      split_ifs with h
      · have := DegreeWindowDiv.deg_le hn blue red' v
        rw [Gᶜ.card_neighborFinset_eq_degree] at this
        omega
      · have := DegreeWindowDiv.compl_deg_lt hm hn red blue v h
        omega
    omega
  · unfold hiW
    split_ifs with h
    · have := DegreeWindowDiv.deg_le hm red blue v
      rw [G.card_neighborFinset_eq_degree] at this
      omega
    · have := DegreeWindowDiv.deg_lt hm hn red blue v h
      omega

end Window

/-- A degree outside the window. -/
def outWin (d : ℕ) : Bool := decide (hiW < d) || decide (d + 1 + biW < Cell.N)

/-- `histAcc` with the degree window: degrees outside `[N - m - 2n, 2m + n - 1]` are skipped. -/
def histAccW (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ)) : Bool :=
  decide vals.Nodup && decide (vals.map fN = fs) && decide (vals.map pN = ps) &&
    (List.range Cell.N).all (fun d => outWin d ||
      (decide (fN d ≤ M) && (vals.contains d || decide (fN d + (NV - 1) * M < 0)))) &&
    decide (enumA vals Cell.N 0 0 0 = hists)

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

theorem hist_mem_accW (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ))
    (hc : histAccW vals fs ps M hists = true)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) :
    (∀ u, G.degree u ∈ vals) ∧ vals.map (nDeg G) ∈ hists := by
  simp only [histAccW, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨hnd, rfl⟩, rfl⟩, hwin'⟩, henum⟩ := hc
  have dlt : ∀ u, G.degree u < Cell.N := fun u => by simpa using G.degree_lt_card_verts u
  have hwin : ∀ u, fN (G.degree u) ≤ M ∧ (G.degree u ∈ vals ∨ fN (G.degree u) + (NV - 1) * M < 0) := by
    intro u
    rcases hwin' _ (dlt u) with h | h
    · exfalso
      have w := degree_win G red blue u
      simp only [outWin, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    · exact h
  have tot := rhoAct_totalN G
  have nn : ∀ u, 0 ≤ rhoAct G u := rhoAct_nonneg G red blue
  -- every degree lies in the window
  have deg : ∀ u, G.degree u ∈ vals := by
    intro u
    rcases (hwin u).2 with h | h
    · exact h
    · exfalso
      have h' : fZ (G.degree u) + (NV - 1) * M < 0 := h
      have hs := Finset.add_sum_erase univ (fun i => fZ (G.degree i)) (mem_univ u)
      have hle : ∑ i ∈ univ.erase u, fZ (G.degree i) ≤ (NV - 1) * M := by
        calc ∑ i ∈ univ.erase u, fZ (G.degree i) ≤ ∑ i ∈ univ.erase u, M :=
              sum_le_sum fun i _ => (hwin i).1
          _ = (NV - 1) * M := by
              rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub (Fin.pos u), NV, Nat.cast_one]
      have Snn : 0 ≤ ∑ u, fZ (G.degree u) := by rw [← tot]; exact sum_nonneg (fun u _ => nn u)
      linarith
  refine ⟨deg, ?_⟩
  have hF := sum_fiber (fun u => G.degree u) vals hnd deg fN
  have hP := sum_fiber (fun u => G.degree u) vals hnd deg pN
  have hD := sum_fiber (fun u => G.degree u) vals hnd deg iN
  have h1 := sum_fiber (fun u => G.degree u) vals hnd deg (fun _ => 1)
  have dF : (vals.map (fun d => fN d * (nDeg G d : ℤ))).sum = ∑ u, rhoAct G u := by
    rw [← dot_map, dot_map, tot]; exact hF.symm
  have dP : (vals.map (fun d => pN d * (nDeg G d : ℤ))).sum = ∑ u, parBit (G.degree u) := by
    exact hP.symm
  have dD : (vals.map (fun d => iN d * (nDeg G d : ℤ))).sum = ∑ u, (G.degree u : ℤ) := by
    exact hD.symm
  have hsum : (vals.map (nDeg G)).sum = Cell.N := by
    have e : (((vals.map (nDeg G)).sum : ℕ) : ℤ) = (Cell.N : ℤ) := by
      rw [Nat.cast_list_sum, List.map_map]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at h1
      rw [h1]; rfl
    exact_mod_cast e
  have hmem := enumA_complete (nDeg G) vals Cell.N 0 0 0 hsum
    (by rw [zero_add, dF]; exact sum_nonneg (fun u _ => nn u))
    (by rw [zero_add, dF]; exact rhoAct_sum_even G)
    (by
      rw [zero_add, zero_add, dF, dP]
      refine sum_le_sum (fun u _ => ?_)
      have h1 := rhoAct_mod G u
      have h2 := nn u
      omega)
    (by
      rw [zero_add, dD]
      have := congrArg (Nat.cast : ℕ → ℤ) G.sum_degrees_eq_twice_card_edges
      push_cast at this
      omega)
  rw [henum] at hmem
  exact hmem

omit [DecidableRel G.Adj] in
/-- If the windowed check passes and every listed histogram is impossible, then `R(B_m, B_n) ≤ N`. -/
theorem upper_of_accW (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ))
    (hc : histAccW vals fs ps M hists = true)
    (hno : ∀ hv ∈ hists, NoHist vals hv) : LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  intro G
  classical
  by_contra h
  obtain ⟨red, blue⟩ := not_or.mp h
  obtain ⟨deg, mem⟩ := hist_mem_accW G vals fs ps M hists hc red blue
  refine hno _ mem G red blue deg (fun i hi => ?_)
  simp [nDeg, List.getD_eq_getElem?_getD, hi]

/-- The window checks of `histAccW` (without the list of histograms). -/
def histWinW (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) : Bool :=
  decide vals.Nodup && decide (vals.map fN = fs) && decide (vals.map pN = ps) &&
    (List.range Cell.N).all (fun d => outWin d ||
      (decide (fN d ≤ M) && (vals.contains d || decide (fN d + (NV - 1) * M < 0))))

/-- `R(B_m, B_n) ≤ N` from the windowed check and the root `(1, 0)` of the tree. -/
theorem upper_of_goodEW (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hw : histWinW vals fs ps M = true)
    (g : GoodE vals 1 0) : LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  have e1 : decPre 1 = [] := rfl
  unfold GoodE at g
  rw [e1, mkNdM_nil] at g
  apply upper_of_accW vals fs ps M (enumA vals Cell.N 0 0 0)
  · simp only [histAccW, decide_true, Bool.and_true]
    exact hw
  · intro hv hmem
    have := g hv (by simpa [dotL_nil] using hmem)
    simp only [List.nil_append] at this
    apply this
    rw [nd0, map_range_getD _ vals, clsZ, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _
    exact ⟨rfl, le_rfl, by positivity, fun h => by simp at h⟩

end LeapsInBounds.Proofs.BookRamseyGen
