module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.SnakeFourUpper
import Mathlib.Tactic

/-!
The four-cube has no induced cycle longer than eight edges (Kautz, 1958).
Deleting one vertex of an induced cycle produces an induced path. The path
bound gives at most nine edges for the cycle, and bipartiteness excludes nine.
-/

namespace LeapsInBounds.Proofs.CoilFourUpper

open SnakeInTheBox

/-- Deleting the last vertex of a coil on k+3 vertices gives a snake of k+1 edges. -/
public theorem delete_last {n k : ℕ} {c : Fin (k + 3) → Fin n → Bool}
    (hc : IsCoil c) : IsSnake (fun i : Fin (k + 2) => c (i.castLE (by omega))) := by
  constructor
  · intro i j h
    exact Fin.ext (congrArg (fun t : Fin (k + 3) => t.val) (hc.2.1 h))
  · intro i j
    rw [hc.2.2]
    have hi : i.val + 1 < k + 3 := by omega
    have hj : j.val + 1 < k + 3 := by omega
    simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

private def color (v : Fin 4 → Bool) : Bool :=
  xor (xor (v 0) (v 1)) (xor (v 2) (v 3))

private theorem edge_flips : ∀ u v : Fin 4 → Bool, Adj u v → color v = !(color u) := by
  unfold Adj
  decide +kernel

/-- Alternating two colors around a cycle of odd length cannot return to its initial color. -/
private theorem not_nine (f : Fin 9 → Bool) (step : ∀ i, f (i + 1) = !(f i)) : False := by
  have two (i : Fin 9) : f (i + 1 + 1) = f i := by rw [step, step, Bool.not_not]
  have h : f 8 = f 0 := (two 6).trans ((two 4).trans ((two 2).trans (two 0)))
  have close : f 0 = !(f 8) := step 8
  rw [h] at close
  cases h0 : f 0 <;> simp [h0] at close

/-- Kautz's eight-edge upper bound for induced cycles in the four-cube. -/
public theorem upper : CoilUpperBound 4 8 := by
  intro m c hc
  have hm := hc.1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have bound := SnakeFourUpper.upper (k + 1) _ (delete_last hc)
  by_contra! h
  have hk : k = 6 := by omega
  subst k
  apply not_nine (fun i => color (c i))
  intro i
  apply edge_flips
  apply (hc.2.2 i (i + 1)).mpr
  exact Or.inl (by rfl)

end LeapsInBounds.Proofs.CoilFourUpper
