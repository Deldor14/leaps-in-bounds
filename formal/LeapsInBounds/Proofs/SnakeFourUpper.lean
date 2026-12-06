module

public import LeapsInBounds.Statements.SnakeInTheBox
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Induced paths in the four-dimensional cube

Translate the initial vertex to zero using bitwise XOR. A vertex extends
an induced path only if it is a neighbor of its endpoint and neither equals
nor is adjacent to any earlier vertex. The kernel checks that no sequence
of eight such extensions starts at zero.
-/

namespace LeapsInBounds.Proofs.SnakeFourUpper

open SnakeInTheBox

private abbrev Vertex := Fin 4 → Bool

private def code (v : Vertex) : ℕ :=
  (v 0).toNat + 2 * (v 1).toNat + 4 * (v 2).toNat + 8 * (v 3).toNat

private def neighbors (u : ℕ) : List ℕ := [1, 2, 4, 8].map (fun b => b ^^^ u)

private theorem encoding_injective : ∀ u v : Vertex, code u = code v → u = v := by
  decide +kernel

private theorem encoding_adjacent : ∀ u v : Vertex,
    hammingDist u v = 1 ↔ code v ∈ neighbors (code u) := by
  decide +kernel

private lemma xor_cancel (u v z : ℕ) : u ^^^ z = v ^^^ z ↔ u = v := by
  constructor
  · intro h
    simpa [Nat.xor_assoc] using congrArg (fun x => x ^^^ z) h
  · exact fun h => congrArg (fun x => x ^^^ z) h

private lemma shift_neighbors (u v z : ℕ) :
    v ^^^ z ∈ neighbors (u ^^^ z) ↔ v ∈ neighbors u := by
  simp only [neighbors, List.mem_map, ← Nat.xor_assoc, xor_cancel]

private def extendsPath : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k + 1, u, past => (neighbors u).any fun v =>
      past.all (fun w => decide (w ≠ v ∧ v ∉ neighbors w)) && extendsPath k v (u :: past)

/-- Every induced path is represented in the bounded recursion. -/
private lemma detects {last : ℕ} (f : ℕ → ℕ)
    (step : ∀ i < last, f (i + 1) ∈ neighbors (f i))
    (apart : ∀ i j, i + 1 < j → j ≤ last → f i ≠ f j ∧ f j ∉ neighbors (f i))
    (k i : ℕ) (fits : i + k ≤ last) (past : List ℕ)
    (earlier : ∀ w ∈ past, ∃ l < i, w = f l) : extendsPath k (f i) past = true := by
  induction k generalizing i past with
  | zero => rfl
  | succ k ih =>
    simp only [extendsPath, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨f (i + 1), step i (by omega), ?_, ih (i + 1) (by omega) (f i :: past) ?_⟩
    · intro w hw
      obtain ⟨l, hl, rfl⟩ := earlier w hw
      exact apart l (i + 1) (by omega) (by omega)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨i, by omega, rfl⟩
      · obtain ⟨l, hl, h⟩ := earlier w hw
        exact ⟨l, by omega, h⟩

private theorem no_eight : extendsPath 8 0 [] = false := by decide +kernel

/-- Davies' upper bound for the longest induced path in the four-cube. -/
public theorem upper : UpperBound 4 7 := by
  intro m p hp
  by_contra! h
  let ix (i : ℕ) : Fin (m + 1) := ⟨min i 8, by omega⟩
  let f (i : ℕ) := code (p (ix i)) ^^^ code (p (ix 0))
  have val (i : ℕ) (hi : i ≤ 8) : (ix i).val = i := Nat.min_eq_left hi
  have adj (i j : ℕ) : f j ∈ neighbors (f i) ↔ Adj (p (ix i)) (p (ix j)) :=
    (shift_neighbors _ _ _).trans (encoding_adjacent _ _).symm
  have step (i : ℕ) (hi : i < 8) : f (i + 1) ∈ neighbors (f i) := by
    apply (adj _ _).mpr
    apply (hp.2 _ _).mpr
    left; rw [val i (by omega), val (i+1) (by omega)]
  have apart (i j : ℕ) (hgap : i + 1 < j) (hj : j ≤ 8) :
      f i ≠ f j ∧ f j ∉ neighbors (f i) := by
    have vi := val i (by omega)
    have vj := val j hj
    constructor
    · intro eq
      have hh := hp.1 (encoding_injective _ _ ((xor_cancel _ _ _).mp eq))
      have := congrArg Fin.val hh
      omega
    · intro ha
      have := (hp.2 _ _).mp ((adj i j).mp ha)
      omega
  have found := detects f step apart 8 0 (by decide) [] (by simp)
  have f0 : f 0 = 0 := Nat.xor_self _
  rw [f0, no_eight] at found
  contradiction

end LeapsInBounds.Proofs.SnakeFourUpper
