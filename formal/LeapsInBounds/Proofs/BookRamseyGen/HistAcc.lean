module

public import LeapsInBounds.Proofs.BookRamseyGen.HistFast

/-!
# Book Ramsey cells: the completeness check for the degree histograms with accumulators

`histCheck` (`Hist`) materialises all count vectors and scans `hists` for each of them; `histFast` (`HistFast`)
avoids the list but still recomputes three dot products at every leaf and scans `hists` linearly. Both keep
too many kernel terms. Here the enumeration `enumA` carries the three sums `∑ f k`, `∑ p k`, `∑ d k` as
accumulators (constant work per node and per leaf), prunes with the maximum of the remaining weights, and
returns the passing count vectors in lexicographic order. The check `histAcc` compares this list with `hists`
by one equality, so `hists` must be given in the same order (sorted). For the cell `(5, 10, 31)` the
enumeration visits `8 073` nodes and returns the `531` histograms.

`histAcc` has the same arguments as `histCheck`, and `upper_of_acc` has the same conclusion as
`upper_of_check`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- The count vectors over the degrees `ds` with total `left`, extending accumulated sums `aF = ∑ f k`,
`aP = ∑ p k`, `aD = ∑ d k`, that pass the budget, parity and degree-sum tests; branches with
`aF + (max of the remaining f) * left < 0` are pruned. In lexicographic order. -/
def enumA : List ℕ → ℕ → ℤ → ℤ → ℤ → List (List ℕ)
  | [], left, aF, aP, aD =>
      if decide (left = 0) && decide (aF % 2 = 0) && decide (aP ≤ aF) && decide (aD % 2 = 0) then [[]] else []
  | d :: ds, left, aF, aP, aD =>
      (List.range (left + 1)).flatMap (fun (k : ℕ) =>
        forceInt (aF + fN d * (k : ℤ)) (fun aF' => forceNat (left - k) (fun left' =>
          if aF' + maxL (ds.map fN) * (left' : ℤ) < 0 then [] else
            forceInt (aP + pN d * (k : ℤ)) (fun aP' => forceInt (aD + iN d * (k : ℤ)) (fun aD' =>
              (enumA ds left' aF' aP' aD').map (k :: ·))))))

omit [Cell] in
theorem sum_map_le_maxL (k : ℕ → ℕ) (ds : List ℕ) (g : ℕ → ℤ) :
    (ds.map (fun d => g d * (k d : ℤ))).sum ≤ maxL (ds.map g) * (((ds.map k).sum : ℕ) : ℤ) :=
  sum_le_bound (maxL (ds.map g)) k g ds (fun _d hd => le_maxL _ _ (List.mem_map_of_mem hd))

/-- Every count vector that passes the tests is listed by `enumA`. -/
theorem enumA_complete (k : ℕ → ℕ) :
    ∀ (ds : List ℕ) (left : ℕ) (aF aP aD : ℤ), (ds.map k).sum = left →
      0 ≤ aF + (ds.map (fun d => fN d * (k d : ℤ))).sum →
      (aF + (ds.map (fun d => fN d * (k d : ℤ))).sum) % 2 = 0 →
      aP + (ds.map (fun d => pN d * (k d : ℤ))).sum ≤ aF + (ds.map (fun d => fN d * (k d : ℤ))).sum →
      (aD + (ds.map (fun d => iN d * (k d : ℤ))).sum) % 2 = 0 →
      ds.map k ∈ enumA ds left aF aP aD
  | [], left, aF, aP, aD, hs, _, h1, h2, h3 => by
    simp only [List.map_nil, List.sum_nil, add_zero] at hs h1 h2 h3
    subst hs
    simp [enumA, h1, h2, h3]
  | d :: ds, left, aF, aP, aD, hs, h0, h1, h2, h3 => by
    simp only [List.map_cons, List.sum_cons] at hs h0 h1 h2 h3
    simp only [List.map_cons, enumA, List.mem_flatMap, List.mem_range, forceInt_eq, forceNat_eq]
    refine ⟨k d, by omega, ?_⟩
    have hrest := sum_map_le_maxL k ds fN
    have hsub : left - k d = (ds.map k).sum := by omega
    rw [hsub]
    have hnot : ¬ (aF + fN d * (k d : ℤ) + maxL (ds.map fN) * (((ds.map k).sum : ℕ) : ℤ) < 0) :=
      not_lt.mpr (by linarith)
    simp only [hnot, ↓reduceIte, List.mem_map]
    refine ⟨ds.map k, enumA_complete k ds _ _ _ _ rfl (by linarith) (by rw [← h1]; ring_nf)
      (by linarith) (by rw [← h3]; ring_nf), rfl⟩

/-- The window `vals` and the sorted list `hists` are complete for the cell. -/
def histAcc (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ)) : Bool :=
  decide vals.Nodup && decide (vals.map fN = fs) && decide (vals.map pN = ps) &&
    fs.all (fun f => decide (f ≤ M)) &&
    (List.range Cell.N).all (fun d => decide (fN d ≤ M) && (vals.contains d || decide (fN d + (NV - 1) * M < 0))) &&
    decide (enumA vals Cell.N 0 0 0 = hists)

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

theorem hist_mem_acc (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ))
    (hc : histAcc vals fs ps M hists = true)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) :
    (∀ u, G.degree u ∈ vals) ∧ vals.map (nDeg G) ∈ hists := by
  simp only [histAcc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨hnd, rfl⟩, rfl⟩, hvM⟩, hwin⟩, henum⟩ := hc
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
/-- If the window and the sorted list of histograms are complete and every listed histogram is impossible, then
`R(B_m, B_n) ≤ N`. -/
theorem upper_of_acc (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hists : List (List ℕ))
    (hc : histAcc vals fs ps M hists = true)
    (hno : ∀ hv ∈ hists, NoHist vals hv) : LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  intro G
  classical
  by_contra h
  obtain ⟨red, blue⟩ := not_or.mp h
  obtain ⟨deg, mem⟩ := hist_mem_acc G vals fs ps M hists hc red blue
  refine hno _ mem G red blue deg (fun i hi => ?_)
  simp [nDeg, List.getD_eq_getElem?_getD, hi]

end LeapsInBounds.Proofs.BookRamseyGen
