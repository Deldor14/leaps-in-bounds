module

public import LeapsInBounds.Proofs.BookRamseyGen.HistL

/-!
# Book Ramsey cells: a light completeness check for the degree histograms

`histCheck` in `LeapsInBounds.Proofs.BookRamseyGen.Hist` enumerates the count vectors with the single bound
`f ≤ M` and collects them in a list. Here the enumeration prunes with the maximum of the remaining weights
(`maxL`) and checks every surviving count vector at once (`allH`), without building a list. For the cell
`(5, 10, 31)` this visits about `1.6 * 10^4` nodes.

`histFast` has the same arguments as `histCheck`, and `upper_of_fast` has the same conclusion as
`upper_of_check`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- The maximum of a non-empty list; `0` for the empty list. -/
def maxL : List ℤ → ℤ
  | [] => 0
  | [f] => f
  | f :: g :: r => max f (maxL (g :: r))

omit [Cell] in
theorem le_maxL : ∀ (l : List ℤ) (x : ℤ), x ∈ l → x ≤ maxL l
  | [], x, h => by simp at h
  | [f], x, h => by
    simp only [List.mem_singleton] at h
    rw [h, maxL]
  | f :: g :: r, x, h => by
    rw [maxL]
    rcases List.mem_cons.mp h with e | h'
    · rw [e]
      exact le_max_left _ _
    · exact (le_maxL (g :: r) x h').trans (le_max_right _ _)

/-- Every count vector with total `left` over the weights `fs`, with `acc + ∑ f k ≥ 0`, satisfies `P` when
appended to the reversed prefix `pre`. Branches are pruned by `acc + (max of the remaining f) * left ≥ 0`. -/
def allH (P : List ℕ → Bool) : List ℤ → ℕ → ℤ → List ℕ → Bool
  | [], left, _, pre => if left = 0 then P pre.reverse else true
  | f :: fs, left, acc, pre =>
      (List.range (left + 1)).all (fun (k : ℕ) =>
        forceInt (acc + f * (k : ℤ)) (fun acc' => forceNat (left - k) (fun left' =>
          if acc' + maxL fs * (left' : ℤ) < 0 then true else allH P fs left' acc' (k :: pre))))

omit [Cell] in
theorem allH_complete {α : Type} (P : List ℕ → Bool) (k : α → ℕ) (f : α → ℤ) :
    ∀ (ds : List α) (left : ℕ) (acc : ℤ) (pre : List ℕ), (ds.map k).sum = left →
      0 ≤ acc + (ds.map (fun d => f d * (k d : ℤ))).sum → allH P (ds.map f) left acc pre = true →
      P (pre.reverse ++ ds.map k) = true
  | [], left, acc, pre, hs, _, h => by
    simp only [List.map_nil, List.sum_nil] at hs
    subst hs
    simpa [allH] using h
  | d :: ds, left, acc, pre, hs, h0, h => by
    simp only [List.map_cons, List.sum_cons] at hs h0
    simp only [List.map_cons, allH, List.all_eq_true, List.mem_range, forceInt_eq, forceNat_eq] at h
    have hk := h (k d) (by omega)
    have hrest := sum_le_bound (maxL (ds.map f)) k f ds
      (fun d' hd' => le_maxL _ _ (List.mem_map_of_mem hd'))
    have hsub : left - k d = (ds.map k).sum := by omega
    rw [hsub] at hk
    have hnot : ¬ (acc + f d * (k d : ℤ) + maxL (ds.map f) * (((ds.map k).sum : ℕ) : ℤ) < 0) :=
      not_lt.mpr (by linarith)
    simp only [hnot, ite_false] at hk
    have := allH_complete P k f ds _ _ (k d :: pre) rfl (by linarith) hk
    simpa [List.reverse_cons, List.append_assoc] using this

/-- The window `vals` and the list `hists` are complete for the cell (light version of `histCheck`). -/
def histFast (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ)) : Bool :=
  decide vals.Nodup && decide (vals.map fN = fs) && decide (vals.map pN = ps) &&
    fs.all (fun f => decide (f ≤ M)) &&
    (List.range Cell.N).all (fun d => decide (fN d ≤ M) && (vals.contains d || decide (fN d + (NV - 1) * M < 0))) &&
    allH (fun x => !(okH fs ps vals x) || hists.contains x) fs Cell.N 0 []

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

theorem hist_mem_fast (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ))
    (hc : histFast vals fs ps M hists = true)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) :
    (∀ u, G.degree u ∈ vals) ∧ vals.map (nDeg G) ∈ hists := by
  simp only [histFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨hnd, rfl⟩, rfl⟩, hvM⟩, hwin⟩, henum⟩ := hc
  replace hvM : ∀ d ∈ vals, fN d ≤ M := fun d hd => hvM _ (List.mem_map_of_mem hd)
  have tot := rhoAct_totalN G
  have nn : ∀ u, 0 ≤ rhoAct G u := rhoAct_nonneg G red blue
  have Snn : 0 ≤ ∑ u, fZ (G.degree u) := by rw [← tot]; exact sum_nonneg (fun u _ => nn u)
  have dlt : ∀ u, G.degree u < Cell.N := fun u => by simpa using G.degree_lt_card_verts u
  -- every degree lies in the window
  have deg : ∀ u, G.degree u ∈ vals := by
    intro u
    rcases (hwin _ (dlt u)).2 with h | h
    · exact h
    · exfalso
      have h' : fZ (G.degree u) + (NV - 1) * M < 0 := h
      have hs := Finset.add_sum_erase univ (fun i => fZ (G.degree i)) (mem_univ u)
      have hle : ∑ i ∈ univ.erase u, fZ (G.degree i) ≤ (NV - 1) * M := by
        calc ∑ i ∈ univ.erase u, fZ (G.degree i) ≤ ∑ i ∈ univ.erase u, M :=
              sum_le_sum fun i _ => (hwin _ (dlt i)).1
          _ = (NV - 1) * M := by
              rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub (Fin.pos u), NV, Nat.cast_one]
      linarith
  refine ⟨deg, ?_⟩
  have hF := sum_fiber (fun u => G.degree u) vals hnd deg fN
  have hP := sum_fiber (fun u => G.degree u) vals hnd deg pN
  have hD := sum_fiber (fun u => G.degree u) vals hnd deg iN
  have h1 := sum_fiber (fun u => G.degree u) vals hnd deg (fun _ => 1)
  have dF : dot (vals.map (nDeg G)) (vals.map fN) = ∑ u, rhoAct G u := by
    rw [dot_map, tot]; exact hF.symm
  have dP : dot (vals.map (nDeg G)) (vals.map pN) = ∑ u, parBit (G.degree u) := by
    rw [dot_map]; exact hP.symm
  have dD : dot (vals.map (nDeg G)) (vals.map iN) = ∑ u, (G.degree u : ℤ) := by
    rw [dot_map]; exact hD.symm
  have hsum : (vals.map (nDeg G)).sum = Cell.N := by
    have e : (((vals.map (nDeg G)).sum : ℕ) : ℤ) = (Cell.N : ℤ) := by
      rw [Nat.cast_list_sum, List.map_map]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at h1
      rw [h1]; rfl
    exact_mod_cast e
  have h0 : 0 ≤ (0 : ℤ) + (vals.map (fun d => fN d * (nDeg G d : ℤ))).sum := by
    rw [zero_add, ← dot_map vals (nDeg G) fN, dF, tot]; exact Snn
  have hok : okH (vals.map fN) (vals.map pN) vals (vals.map (nDeg G)) = true := by
    simp only [okH, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [dF]; exact rhoAct_sum_even G
    · rw [dF, dP]
      refine sum_le_sum (fun u _ => ?_)
      have h1 := rhoAct_mod G u
      have h2 := nn u
      omega
    · rw [dD]
      have := congrArg (Nat.cast : ℕ → ℤ) G.sum_degrees_eq_twice_card_edges
      push_cast at this
      omega
  have hP := allH_complete _ (nDeg G) fN vals Cell.N 0 [] hsum h0 henum
  rw [List.reverse_nil, List.nil_append, hok] at hP
  simpa using hP

omit [DecidableRel G.Adj] in
/-- If the window and the list of histograms are complete and every listed histogram is impossible, then
`R(B_m, B_n) ≤ N`. -/
theorem upper_of_fast (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ))
    (hc : histFast vals fs ps M hists = true)
    (hno : ∀ hv ∈ hists, NoHist vals hv) : LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  intro G
  classical
  by_contra h
  obtain ⟨red, blue⟩ := not_or.mp h
  obtain ⟨deg, mem⟩ := hist_mem_fast G vals fs ps M hists hc red blue
  refine hno _ mem G red blue deg (fun i hi => ?_)
  simp [nDeg, List.getD_eq_getElem?_getD, hi]

end LeapsInBounds.Proofs.BookRamseyGen
