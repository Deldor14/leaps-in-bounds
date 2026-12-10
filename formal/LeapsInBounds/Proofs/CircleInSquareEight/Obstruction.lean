module

public import LeapsInBounds.Proofs.CircleInSquareEight.Data

/-! # Eight separated regions require four points in the central square -/

@[expose] public section
namespace LeapsInBounds.Proofs.CircleInSquareEight


private def row (g : Fin 8) := (List.finRange 40).filter (fun r => group r = g)

private def search : List (Fin 8) → List Region → Bool
  | [], seen => decide (4 ≤ seen.countP inner)
  | g :: gs, seen => (row g).all fun r =>
      !(seen.all (adj r)) || search gs (r :: seen)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem obstruction : search [0,1,2,3,4,5,6,7] [] = true := by decide +kernel

private theorem next_choice {g : Fin 8} {gs : List (Fin 8)} {seen : List Region} {r : Region}
    (h : search (g :: gs) seen = true) (hr : group r = g) (ha : seen.all (adj r) = true) :
    search gs (r :: seen) = true := by
  have hh := List.all_eq_true.mp h r (List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using hr⟩)
  simpa only [ha,Bool.not_true,Bool.false_or] using hh

theorem four_indices (f : Fin 8 → Region) (hg : ∀ i, group (f i)=i)
    (ha : ∀ i j, i ≠ j → adj (f i) (f j)=true) :
    ∃ k : Fin 4 → Fin 8, Function.Injective k ∧ ∀ i, inner (f (k i)) = true := by
  have h0 := next_choice obstruction (hg 0) (by simp only [List.all_nil])
  have h1 := next_choice h0 (hg 1) (by simp only [List.all_cons, List.all_nil, Bool.true_and, ha 1 0 (by decide)])
  have h2 := next_choice h1 (hg 2) (by simp only [List.all_cons, List.all_nil, Bool.true_and, ha 2 0 (by decide), ha 2 1 (by decide)])
  have h3 := next_choice h2 (hg 3) (by simp only [List.all_cons, List.all_nil, Bool.true_and, ha 3 0 (by decide), ha 3 1 (by decide), ha 3 2 (by decide)])
  have h4 := next_choice h3 (hg 4) (by simp only [List.all_cons, List.all_nil, Bool.true_and, ha 4 0 (by decide), ha 4 1 (by decide), ha 4 2 (by decide), ha 4 3 (by decide)])
  have h5 := next_choice h4 (hg 5) (by simp only [List.all_cons, List.all_nil, Bool.true_and, ha 5 0 (by decide), ha 5 1 (by decide), ha 5 2 (by decide), ha 5 3 (by decide), ha 5 4 (by decide)])
  have h6 := next_choice h5 (hg 6) (by simp only [List.all_cons, List.all_nil, Bool.true_and, ha 6 0 (by decide), ha 6 1 (by decide), ha 6 2 (by decide), ha 6 3 (by decide), ha 6 4 (by decide), ha 6 5 (by decide)])
  have h7 := next_choice h6 (hg 7) (by simp only [List.all_cons, List.all_nil, Bool.true_and, ha 7 0 (by decide), ha 7 1 (by decide), ha 7 2 (by decide), ha 7 3 (by decide), ha 7 4 (by decide), ha 7 5 (by decide), ha 7 6 (by decide)])

  let allIds : List (Fin 8) := [7,6,5,4,3,2,1,0]
  let good := allIds.filter (fun i => inner (f i))
  have card : 4 ≤ good.length := by
    change 4 ≤ (allIds.filter (inner ∘ f)).length
    rw [← List.countP_eq_length_filter, ← List.countP_map]
    exact of_decide_eq_true h7
  have nodup : good.Nodup := (by decide : allIds.Nodup).filter _
  let k (i : Fin 4) := good.get (Fin.castLE card i)
  refine ⟨k, fun i j h => ?_, fun i => ?_⟩
  · have eq := nodup.get_inj_iff.mp h
    exact (Fin.castLE_injective card) eq
  · exact (List.mem_filter.mp (good.get_mem _)).2

end LeapsInBounds.Proofs.CircleInSquareEight
