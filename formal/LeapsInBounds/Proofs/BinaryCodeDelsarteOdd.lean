module

public import LeapsInBounds.Proofs.BinaryCode.FastEval
import Mathlib.Tactic

/-! The odd-cardinality refinement of the Delsarte inequalities, as in
Theorem 4 of Agrell, Vardy and Zeger. Every Walsh character has an odd
integer sum on an odd-sized code, so its squared sum is at least one. -/

namespace LeapsInBounds.Proofs.BinaryCodeDelsarteOdd

open Finset BinaryCode

private theorem signed_square {α : Type*} (C : Finset α) (odd : C.card % 2 = 1)
    (f : α → ℤ) (unit : ∀ x, f x * f x = 1) :
    1 ≤ (∑ x ∈ C, f x) * (∑ x ∈ C, f x) := by
  classical
  have sign (x) : f x = 1 - 2 * (if f x = -1 then 1 else 0 : ℤ) := by
    rcases mul_self_eq_one_iff.mp (unit x) with h | h <;> simp [h]
  have sum_eq : (∑ x ∈ C, f x) = (C.card : ℤ) - 2 * ∑ x ∈ C, (if f x = -1 then 1 else 0 : ℤ) := by
    calc _ = ∑ x ∈ C, (1 - 2 * (if f x = -1 then 1 else 0 : ℤ)) :=
            sum_congr rfl fun x _ => sign x
         _ = _ := by rw [sum_sub_distrib, ← mul_sum]; simp only [sum_const, nsmul_eq_mul, mul_one]
  have nz : (∑ x ∈ C, f x) ≠ 0 := by omega
  have sq := (one_le_sq_iff_one_le_abs (∑ x ∈ C, f x)).mpr (Int.one_le_abs nz)
  simpa only [pow_two] using sq

/-- For an odd number of words, each Krawtchouk pair sum is at least
its diagonal value, independently of the minimum distance. -/
public theorem odd_pair_sum {n : ℕ} (C : Finset (Fin n → Fin 2))
    (odd : C.card % 2 = 1) (t : ℕ) :
    krawtchouk n t 0 ≤ ∑ x ∈ C, ∑ y ∈ C, krawtchouk n t (hammingDist x y) := by
  let T := (univ : Finset (Fin n)).powersetCard t
  have unit (S : Finset (Fin n)) (x : Fin n → Fin 2) :
      walshChar S x * walshChar S x = 1 := by simp [walshChar_mul]
  let z : Fin n → Fin 2 := fun _ => 0
  have diag := sum_walshChar_mul_eq_krawtchouk t z z
  simp only [hammingDist_self, unit] at diag
  rw [← diag]
  simp_rw [← sum_walshChar_mul_eq_krawtchouk]
  calc
    _ ≤ ∑ S ∈ T, (∑ x ∈ C, walshChar S x) * (∑ y ∈ C, walshChar S y) :=
      sum_le_sum fun S _ => signed_square C odd (walshChar S) (unit S)
    _ = ∑ S ∈ T, ∑ x ∈ C, ∑ y ∈ C, walshChar S x * walshChar S y := by
      simp only [sum_mul]
      simp only [mul_sum]
    _ = _ := by
      rw [sum_comm (s := T) (t := C)]
      exact sum_congr rfl fun x _ => sum_comm

public theorem odd_polynomial_lower {n : ℕ} (C : Finset (Fin n → Fin 2)) (odd : C.card % 2 = 1)
    (p : List ℕ) :
    evalKrawPoly n p 0 ≤ ∑ x ∈ C, ∑ y ∈ C, evalKrawPoly n p (hammingDist x y) := by
  unfold evalKrawPoly
  calc
    _ ≤ ∑ t ∈ range p.length, (p.getD t 0 : ℤ) *
        (∑ x ∈ C, ∑ y ∈ C, krawtchouk n t (hammingDist x y)) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (odd_pair_sum C odd t) (by positivity)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm (s := range p.length) (t := C)]
      exact sum_congr rfl fun x _ => sum_comm

/-- Sum the pointwise upper bound on the off-diagonal entries of a radial
polynomial over an even-distance code. -/
public theorem radial_pair_upper {n e : ℕ} (a : ℤ) (P : ℕ → ℤ)
    (C : Finset (Fin (n+1) → Fin 2)) (hC : IsCode (2*e) C)
    (evenDist : ∀ x ∈ C, ∀ y ∈ C, hammingDist x y % 2 = 0)
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 → a + P i.val ≤ 0) :
    (C.card : ℤ) * (C.card * a) + (∑ x ∈ C, ∑ y ∈ C, P (hammingDist x y)) ≤
      C.card * (a + P 0) := by
  have row (x) (hx : x ∈ C) :
      (∑ y ∈ C, ((a : ℤ) + P (hammingDist x y))) ≤ a + P 0 := by
    rw [← sum_erase_add _ _ hx, hammingDist_self]
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro y hy
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    have le := hammingDist_le_card_fintype (x := x) (y := y)
    simp only [Fintype.card_fin] at le
    exact
      away ⟨hammingDist x y, by omega⟩ (hC x hx y hy hne.symm) (evenDist x hx y hy)
  simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_add] using sum_le_sum row

/-- Remove the last odd cardinality from a pure Delsarte polynomial bound.
The constant coefficient is split off from the remaining polynomial. -/
public theorem upper_of_odd_rounding {n e k a : ℕ} {p : List ℕ}
    (prev : UpperBound (n+1) (2*e) (k+1)) (he : 1 ≤ e) (hk : 0 < k)
    (odd : (k+1) % 2 = 1)
    (diag : fastEvalKrawPoly (n+1) p 0 < (a : ℤ) * (k+1))
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      (a : ℤ) + fastEvalKrawPoly (n+1) p i.val ≤ 0) :
    UpperBound (n+1) (2*e) k := by
  intro D hD
  have cap := prev D hD
  by_contra! h
  obtain ⟨C, hsize, hC, evenDist⟩ := exists_evenDist_code_eq_card he hD
  have card : C.card = k+1 := by omega
  let P := evalKrawPoly (n+1) p
  have lo : P 0 ≤ ∑ x ∈ C, ∑ y ∈ C, P (hammingDist x y) := odd_polynomial_lower C (card ▸ odd) p
  have hi := radial_pair_upper (a : ℤ) P C hC evenDist (by simpa only [fastEvalKrawPoly_eq, P] using away)
  rw [card] at hi
  simp only [Nat.cast_add, Nat.cast_one] at hi
  rw [fastEvalKrawPoly_eq] at diag
  change P 0 < _ at diag
  have mul := mul_pos (show (0:ℤ) < k by exact_mod_cast hk) (sub_pos.mpr diag)
  nlinarith only [lo, hi, mul]

public theorem upper_24_6 : UpperBound 24 6 24106 :=
  @upper_of_odd_rounding 23 3 24106 560 [0,420,252,180,90,60,20,12,0,0,0,0,1]
    (@upperBound_of_fastDelsarteCWCert 23 3 24107
      [560,420,252,180,90,60,20,12,0,0,0,0,1] [] 0 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The cardinality refinement excludes 13775. -/
public theorem upper_23_6 : UpperBound 23 6 13774 :=
  @upper_of_odd_rounding 22 3 13774 490
    [0, 336, 216, 135, 75, 40, 16, 6, 0, 0, 0, 1]
    (@upperBound_of_fastDelsarteCWCert 22 3 13775
      [490, 336, 216, 135, 75, 40, 16, 6, 0, 0, 0, 1] [] 0 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The cardinality refinement excludes 151. -/
public theorem upper_23_10 : UpperBound 23 10 150 :=
  @upper_of_odd_rounding 22 5 150 59
    [0, 35, 11, 3]
    (@upperBound_of_fastDelsarteCWCert 22 5 151
      [59, 35, 11, 3] [] 0 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.BinaryCodeDelsarteOdd
