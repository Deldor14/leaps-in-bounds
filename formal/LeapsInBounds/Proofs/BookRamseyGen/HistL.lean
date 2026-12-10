module

public import LeapsInBounds.Proofs.BookRamseyGen.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Book Ramsey cells: the admissible degree histograms, and the final reduction

For a graph of the cell (no red `B_m`, no blue `B_n`, `N` vertices) the row deficits satisfy
`∑_u rho_u = ∑_u f(d_u)` with `rho_u ≥ 0`, `rho_u ≡ CR d_u + CB (N - 1 - d_u) (mod 2)` and `∑_u rho_u` even.
With a bound `f ≤ M` this confines every degree to a window `vals` and the vector of degree counts to a finite
list, produced by a pruned enumeration (`enumH`) and compared with the given list `hists` by a Boolean check
(`histCheck`). If every listed histogram is impossible, the cell's upper bound follows (`upper_of_check`).

The deficit, parity and balance lemmas follow `LeapsInBounds.Proofs.BookRamseyGap34`, which extends Dai and Lin
(arXiv:2606.07214) and Kalfus and Lidicky (arXiv:2606.05629). The overall method follows upstream PR 334 (tre1d).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- `∑ w_i k_i` for a count vector `ks` and weights `ws`. -/
def dot (ks : List ℕ) (ws : List ℤ) : ℤ := (List.zipWith (fun (k : ℕ) (w : ℤ) => w * (k : ℤ)) ks ws).sum

omit [Cell] in
theorem dot_map {α : Type} (ds : List α) (k : α → ℕ) (w : α → ℤ) :
    dot (ds.map k) (ds.map w) = (ds.map (fun d => w d * (k d : ℤ))).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]

/-- `k n`, with `n` evaluated first (kernel reduction is lazy; matching forces the value). -/
def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

omit [Cell] in
theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by cases n <;> rfl

def forceInt {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat n => forceNat n (fun n' => k (Int.ofNat n'))
  | Int.negSucc n => forceNat n (fun n' => k (Int.negSucc n'))

omit [Cell] in
theorem forceInt_eq {α : Type} (z : ℤ) (k : ℤ → α) : forceInt z k = k z := by
  cases z <;> simp [forceInt, forceNat_eq]

/-- Count vectors with total `left` over weights `fs ≤ M`, pruned by `acc + ∑ f k ≥ 0`. -/
def enumH (M : ℤ) : List ℤ → ℕ → ℤ → List (List ℕ)
  | [], left, _ => if left = 0 then [[]] else []
  | f :: fs, left, acc =>
      (List.range (left + 1)).flatMap (fun (k : ℕ) =>
        forceInt (acc + f * (k : ℤ)) (fun acc' => forceNat (left - k) (fun left' =>
          if acc' + M * (left' : ℤ) < 0 then [] else (enumH M fs left' acc').map (k :: ·))))

omit [Cell] in
theorem sum_le_bound {α : Type} (M : ℤ) (k : α → ℕ) (f : α → ℤ) (ds : List α) (hM : ∀ d ∈ ds, f d ≤ M) :
    (ds.map (fun d => f d * (k d : ℤ))).sum ≤ M * (((ds.map k).sum : ℕ) : ℤ) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h1 := ih (fun d hd => hM d (List.mem_cons_of_mem _ hd))
    have h2 : f d * (k d : ℤ) ≤ M * (k d : ℤ) :=
      mul_le_mul_of_nonneg_right (hM d List.mem_cons_self) (Int.natCast_nonneg _)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith

omit [Cell] in
theorem enumH_complete {α : Type} (M : ℤ) (k : α → ℕ) (f : α → ℤ) :
    ∀ (ds : List α) (left : ℕ) (acc : ℤ), (∀ d ∈ ds, f d ≤ M) → (ds.map k).sum = left →
      0 ≤ acc + (ds.map (fun d => f d * (k d : ℤ))).sum → ds.map k ∈ enumH M (ds.map f) left acc
  | [], left, acc, _, hs, _ => by
    simp only [List.map_nil, List.sum_nil] at hs
    subst hs; simp [enumH]
  | d :: ds, left, acc, hM, hs, h0 => by
    simp only [List.map_cons, List.sum_cons] at hs h0
    simp only [List.map_cons, enumH, forceInt_eq, forceNat_eq, List.mem_flatMap, List.mem_range]
    have hM' : ∀ d ∈ ds, f d ≤ M := fun d hd => hM d (List.mem_cons_of_mem _ hd)
    have hrest := sum_le_bound M k f ds hM'
    have hsub : left - k d = (ds.map k).sum := by omega
    refine ⟨k d, by omega, ?_⟩
    rw [ite_eq_right (by rw [hsub]; exact not_lt.mpr (by linarith))]
    exact List.mem_map.mpr ⟨_, enumH_complete M k f ds _ _ hM' hsub.symm (by linarith), rfl⟩

/-- The budget function, the parity bit and the degree, as integer weights of a degree. -/
def fN (d : ℕ) : ℤ := fZ (d : ℤ)
def pN (d : ℕ) : ℤ := parBit (d : ℤ)
def iN (d : ℕ) : ℤ := (d : ℤ)

/-- Total even, parity bits within the total, degree sum even (`fs`, `ps`: budget and parity weights). -/
def okH (fs ps : List ℤ) (vals ks : List ℕ) : Bool :=
  forceInt (dot ks fs) (fun S =>
    decide (S % 2 = 0) && decide (dot ks ps ≤ S) && decide (dot ks (vals.map iN) % 2 = 0))

/-- The window `vals` and the list `hists` are complete for the cell. The weights `fs = f(vals)` and
`ps = parity(vals)` are given as data and compared once. -/
def histCheck (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ)) : Bool :=
  decide vals.Nodup && decide (vals.map fN = fs) && decide (vals.map pN = ps) &&
    fs.all (fun f => decide (f ≤ M)) &&
    (List.range Cell.N).all (fun d => decide (fN d ≤ M) && (vals.contains d || decide (fN d + (NV - 1) * M < 0))) &&
    ((enumH M fs Cell.N 0).filter (okH fs ps vals)).all (fun x => hists.contains x)

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

/-- Number of vertices of red degree `d`. -/
def nDeg (d : ℕ) : ℕ := #(univ.filter (fun u => G.degree u = d))

omit [DecidableRel G.Adj] in
/-- Sums over vertices regroup by the value of a key. -/
theorem sum_fiber {α : Type} [DecidableEq α] (key : Fin Cell.N → α) (K : List α) (hK : K.Nodup)
    (hmem : ∀ u, key u ∈ K) (g : α → ℤ) :
    ∑ u, g (key u) = (K.map (fun k => g k * (#(univ.filter (fun u => key u = k)) : ℤ))).sum := by
  rw [← List.sum_toFinset _ hK,
    ← sum_fiberwise_of_maps_to (g := key) (t := K.toFinset) (fun u _ => List.mem_toFinset.mpr (hmem u))]
  apply sum_congr rfl; intro k _
  rw [sum_congr rfl (fun u hu => by rw [(mem_filter.mp hu).2]), sum_const, nsmul_eq_mul, mul_comm]

theorem tdef_self (u : Fin Cell.N) : tdef G u u = 0 := by simp [tdef, ar_self, ab_self]

theorem rhoAct_mod (u : Fin Cell.N) : rhoAct G u % 2 = parBit (G.degree u) := by
  obtain ⟨z, hz⟩ := rhoAct_par G u
  rw [degree_card] at hz
  simp only [Fintype.card_fin] at hz
  rw [parBit, NV, hz]
  omega

theorem rhoAct_sum_even : (∑ u, rhoAct G u) % 2 = 0 := by
  obtain ⟨z, hz⟩ := even_double_sum (fun u v => tdef G u v) (tdef_symm G) (tdef_self G)
  simp only [rhoAct]
  rw [hz]; omega

theorem hist_mem (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ))
    (hc : histCheck vals fs ps M hists = true)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) :
    (∀ u, G.degree u ∈ vals) ∧ vals.map (nDeg G) ∈ hists := by
  simp only [histCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.contains_iff_mem, List.mem_filter, and_imp] at hc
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
  apply henum
  · have h0 : 0 ≤ (0 : ℤ) + (vals.map (fun d => fN d * (nDeg G d : ℤ))).sum := by
      rw [zero_add, ← dot_map vals (nDeg G) fN, dF, tot]; exact Snn
    exact enumH_complete M (nDeg G) fN vals Cell.N 0 hvM hsum h0
  · simp only [okH, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq]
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

omit [DecidableRel G.Adj] in
/-- If the window and the list of histograms are complete and every listed histogram is impossible, then
`R(B_m, B_n) ≤ N`. -/
theorem upper_of_check (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ))
    (hc : histCheck vals fs ps M hists = true)
    (hno : ∀ hv ∈ hists, NoHist vals hv) : LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  intro G
  classical
  by_contra h
  obtain ⟨red, blue⟩ := not_or.mp h
  obtain ⟨deg, mem⟩ := hist_mem G vals fs ps M hists hc red blue
  refine hno _ mem G red blue deg (fun i hi => ?_)
  simp [nDeg, List.getD_eq_getElem?_getD, hi]

end LeapsInBounds.Proofs.BookRamseyGen
