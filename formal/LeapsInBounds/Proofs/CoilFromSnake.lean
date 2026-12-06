module

public import LeapsInBounds.Statements.SnakeInTheBox
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Upper bounds for induced cycles from path bounds and a two-coloring. -/

namespace LeapsInBounds.Proofs.CoilFromSnake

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

/-- The parity of the number of true coordinates. -/
@[expose] public def color {n : ℕ} (v : Fin n → Bool) : Bool :=
  (List.ofFn v).foldr xor false

private theorem even_end (g : ℕ → Bool) (k : ℕ)
    (step : ∀ i < 2 * k, g (i + 1) = !(g i)) : g (2 * k) = g 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, step _ (by omega),
      step _ (by omega), Bool.not_not, ih (fun i hi => step i (by omega))]

private theorem no_odd {m n : ℕ} (k : ℕ) (size : m = 2 * k + 1)
    (col : (Fin n → Bool) → Bool) (flip : ∀ u v, Adj u v → col v = !(col u))
    (c : Fin m → Fin n → Bool) (hc : IsCoil c) : False := by
  let ix (i : ℕ) : Fin m := ⟨min i (2 * k), by omega⟩
  let g (i : ℕ) := col (c (ix i))
  have val (i : ℕ) (h : i ≤ 2 * k) : (ix i).val = i := Nat.min_eq_left h
  have step (i : ℕ) (h : i < 2 * k) : g (i + 1) = !(g i) := by
    apply flip
    apply (hc.2.2 _ _).mpr
    exact Or.inl (by rw [val _ (by omega), val _ (by omega), Nat.mod_eq_of_lt (by omega)])
  have close : g 0 = !(g (2 * k)) := by
    apply flip
    apply (hc.2.2 _ _).mpr
    exact Or.inl (by rw [val _ le_rfl, val 0 (by omega), ← size, Nat.mod_self])
  rw [even_end g k step] at close
  cases h : g 0 <;> simp [h] at close

/-- An odd upper bound on induced path length yields the next even upper bound
on induced cycle length when adjacency flips a two-coloring. -/
public theorem upper {n k : ℕ} (path : UpperBound n (2 * k + 1))
    (col : (Fin n → Bool) → Bool) (flip : ∀ u v, Adj u v → col v = !(col u)) :
    CoilUpperBound n (2 * k + 2) := by
  intro m c hc
  have hm := hc.1
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have bound := path (r + 1) _ (delete_last hc)
  by_contra! h
  exact no_odd (k + 1) (by omega) col flip c hc

end LeapsInBounds.Proofs.CoilFromSnake
