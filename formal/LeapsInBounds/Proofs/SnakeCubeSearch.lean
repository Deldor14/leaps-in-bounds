module

public import LeapsInBounds.Statements.SnakeInTheBox
import Mathlib.Tactic

/-! A kernel-checked extension test for induced cube paths. The bit set records all
vertices forbidden by earlier vertices, excluding the current endpoint. -/

namespace LeapsInBounds.Proofs.SnakeCubeSearch

open SnakeInTheBox

/-- A cyclic reindexing lets any first transition be assigned to bit zero. -/
@[expose] public def encode {n : ℕ} (r : Fin n) (v : Fin n → Bool) : ℕ :=
  (List.ofFn (fun j : Fin n => (v (j + r)).toNat)).foldr (fun b acc => b + 2 * acc) 0

@[expose] public def bits (n : ℕ) : List ℕ := (List.range n).map (2 ^ ·)

@[expose] public def neighbors (bits : List ℕ) (u : ℕ) : List ℕ :=
  bits.map (fun b => b ^^^ u)

@[expose] public def mask : List ℕ → ℕ
  | [] => 0
  | v :: vs => (2 ^ v) ||| mask vs

private lemma mem_mask (vs : List ℕ) (v : ℕ) : (mask vs).testBit v = true ↔ v ∈ vs := by
  induction vs with
  | nil => simp [mask]
  | cons u us ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

@[expose] public def forbidden (bits : List ℕ) (u : ℕ) : ℕ := mask (u :: neighbors bits u)

@[expose] public def extendsPath (bits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, u, blocked => (neighbors bits u).any fun v =>
      !blocked.testBit v && extendsPath bits k v (blocked ||| forbidden bits u)

private lemma detects (bits : List ℕ) {last : ℕ} (f : ℕ → ℕ)
    (step : ∀ i < last, f (i + 1) ∈ neighbors bits (f i))
    (apart : ∀ i j, i + 1 < j → j ≤ last → f j ∉ f i :: neighbors bits (f i))
    (k i blocked : ℕ) (fits : i + k ≤ last)
    (available : ∀ j, i < j → j ≤ last → blocked.testBit (f j) = false) :
    extendsPath bits k (f i) blocked = true := by
  induction k generalizing i blocked with
  | zero => rfl
  | succ k ih =>
    simp only [extendsPath, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨f (i + 1), step i (by omega), available _ (by omega) (by omega),
      ih (i + 1) _ (by omega) ?_⟩
    intro j hj hj'
    rw [Nat.testBit_or, available j (by omega) hj', Bool.false_or]
    apply Bool.eq_false_iff.mpr
    exact fun h => apart i j hj hj' ((mem_mask _ _).mp h)

private lemma xor_cancel (u v z : ℕ) : u ^^^ z = v ^^^ z ↔ u = v := by
  constructor
  · intro h
    simpa [Nat.xor_assoc] using congrArg (fun x => x ^^^ z) h
  · exact fun h => congrArg (fun x => x ^^^ z) h

private lemma shift_neighbors (bits : List ℕ) (u v z : ℕ) :
    v ^^^ z ∈ neighbors bits (u ^^^ z) ↔ v ∈ neighbors bits u := by
  simp only [neighbors, List.mem_map, ← Nat.xor_assoc, xor_cancel]

/-- Every path can start at zero by translation. The choice of an encoding
permutes coordinates so that the first edge flips bit one. A failed search
for L more steps then proves the upper bound L. -/
public theorem upper_of_search {n L : ℕ} {ι : Type} (bits : List ℕ)
    (encode : ι → (Fin n → Bool) → ℕ)
    (injective : ∀ r, Function.Injective (encode r))
    (adjacent : ∀ r u v, Adj u v ↔ encode r v ∈ neighbors bits (encode r u))
    (orient : ∀ u v, Adj u v → ∃ r, encode r v ^^^ encode r u = 1)
    (empty : extendsPath bits L 1 (forbidden bits 0) = false) : UpperBound n L := by
  intro m p hp
  by_contra! h
  let ix (i : ℕ) : Fin (m + 1) := ⟨min i (L + 1), by omega⟩
  have val (i : ℕ) (hi : i ≤ L + 1) : (ix i).val = i := Nat.min_eq_left hi
  obtain ⟨r, hr⟩ := orient (p (ix 0)) (p (ix 1)) ((hp.2 _ _).mpr (Or.inl (by
    rw [val 0 (by omega), val 1 (by omega)])))
  let f (i : ℕ) := encode r (p (ix i)) ^^^ encode r (p (ix 0))
  have adj (i j : ℕ) : f j ∈ neighbors bits (f i) ↔ Adj (p (ix i)) (p (ix j)) :=
    (shift_neighbors _ _ _ _).trans (adjacent r _ _).symm
  have step (i : ℕ) (hi : i < L + 1) : f (i + 1) ∈ neighbors bits (f i) := by
    apply (adj _ _).mpr
    apply (hp.2 _ _).mpr
    left; rw [val i (by omega), val (i + 1) (by omega)]
  have apart (i j : ℕ) (gap : i + 1 < j) (hj : j ≤ L + 1) :
      f j ∉ f i :: neighbors bits (f i) := by
    have vi := val i (by omega)
    have vj := val j hj
    intro mem
    rcases List.mem_cons.mp mem with eq | ha
    · have eq' := hp.1 (injective r ((xor_cancel _ _ _).mp eq))
      have := congrArg Fin.val eq'
      omega
    · have := (hp.2 _ _).mp ((adj i j).mp ha)
      omega
  have f0 : f 0 = 0 := Nat.xor_self _
  have found := detects bits f step apart L 1 (forbidden bits 0) (by omega) (by
    intro j hj hj'
    apply Bool.eq_false_iff.mpr
    intro mem
    have hh := (mem_mask _ _).mp mem
    rw [← f0] at hh
    exact apart 0 j (by omega) hj' hh)
  change extendsPath bits L (encode r (p (ix 1)) ^^^ encode r (p (ix 0))) _ = true at found
  rw [hr, empty] at found
  contradiction

end LeapsInBounds.Proofs.SnakeCubeSearch
