module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The distance polynomials of a Moore graph

In a Moore graph of degree `d` and diameter `k`, the distance-`i` matrix is `Aᵢ = Gp d i (A)`
for `i ≤ k`, where `G₀ = 1`, `G₁ = X` and `G_{i+1} = X Gᵢ - wᵢ G_{i-1}`, with `w₁ = d` and
`wᵢ = d - 1` for `i ≥ 2` (`DegreeDiameterMooreGraph`). The coefficients `gco d i j` of `Gp d i`,
and the coefficients `cf d a i` of `Xᵃ` in the basis `Gp d i`, are integers, given by
recursions that `decide` can evaluate.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.DegreeDiameterDamerell

open Polynomial Finset

/-- The weights `wᵢ` in `X Gᵢ = G_{i+1} + wᵢ G_{i-1}`. -/
def wt (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => d
  | _ + 2 => (d : ℤ) - 1

/-- The distance polynomials. -/
noncomputable def Gp (d : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | i + 2 => X * Gp d (i + 1) - C (wt d (i + 1) : ℝ) * Gp d i

/-- Shift a coefficient sequence up by one. -/
def shift (c : ℕ → ℤ) (j : ℕ) : ℤ := if j = 0 then 0 else c (j - 1)

/-- The coefficients of `Gp d i`. -/
def gco (d : ℕ) : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | 1, j => if j = 1 then 1 else 0
  | i + 2, j => shift (gco d (i + 1)) j - wt d (i + 1) * gco d i j

lemma X_mul_sum (c : ℕ → ℤ) (N : ℕ) :
    X * ∑ j ∈ range N, C (c j : ℝ) * X ^ j = ∑ j ∈ range (N + 1), C (shift c j : ℝ) * X ^ j := by
  rw [sum_range_succ', mul_sum]
  simp only [shift, add_tsub_cancel_right, Nat.add_one_ne_zero, ite_false, ite_true, Int.cast_zero,
    map_zero, zero_mul, add_zero]
  exact sum_congr rfl fun j _ => by ring

lemma Gp_eq (d : ℕ) : ∀ i K, i < K → Gp d i = ∑ j ∈ range K, C (gco d i j : ℝ) * X ^ j
  | 0, K, h => by simp [Gp, gco, h]
  | 1, K, h => by simp [Gp, gco, h]
  | i + 2, K, h => by
    rw [Gp, Gp_eq d (i + 1) (K - 1) (by omega), Gp_eq d i K (by omega), X_mul_sum,
      show K - 1 + 1 = K by omega, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [gco, Int.cast_sub, Int.cast_mul, map_sub, map_mul]
    ring

lemma X_mul_Gp (d : ℕ) : ∀ i, X * Gp d i = Gp d (i + 1) + C (wt d i : ℝ) * Gp d (i - 1)
  | 0 => by simp [Gp, wt]
  | i + 1 => by rw [Gp, add_tsub_cancel_right]; ring

/-- The coefficients of `Xᵃ` in the basis `Gp d i`. -/
def cf (d : ℕ) : ℕ → ℕ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | a + 1, i => shift (cf d a) i + wt d (i + 1) * cf d a (i + 1)

lemma cf_eq_zero (d : ℕ) : ∀ a i, a < i → cf d a i = 0
  | 0, i, h => by simp [cf]; omega
  | a + 1, i, h => by
    simp only [cf, shift]
    rw [cf_eq_zero d a (i + 1) (by omega)]
    split_ifs with hi
    · omega
    · rw [cf_eq_zero d a (i - 1) (by omega)]; ring

lemma X_pow_eq (d : ℕ) : ∀ a K, a < K → X ^ a = ∑ i ∈ range K, C (cf d a i : ℝ) * Gp d i
  | 0, K, h => by simp [cf, Gp, h]
  | a + 1, K, h => by
    rw [pow_succ', X_pow_eq d a (K - 1) (by omega), mul_sum]
    simp_rw [← mul_assoc, mul_comm X, mul_assoc, X_mul_Gp, mul_add, sum_add_distrib]
    have e1 : ∑ i ∈ range (K - 1), C (cf d a i : ℝ) * Gp d (i + 1) =
        ∑ i ∈ range K, C (shift (cf d a) i : ℝ) * Gp d i := by
      rw [show K = K - 1 + 1 by omega, sum_range_succ' _ (K - 1)]
      simp [shift]
    have e2 : ∑ i ∈ range (K - 1), C (cf d a i : ℝ) * (C (wt d i : ℝ) * Gp d (i - 1)) =
        ∑ i ∈ range K, C ((wt d (i + 1) * cf d a (i + 1) : ℤ) : ℝ) * Gp d i := by
      rw [show K - 1 = K - 2 + 1 by omega, sum_range_succ', show K = K - 2 + 1 + 1 by omega,
        sum_range_succ, sum_range_succ]
      simp only [wt, Int.cast_zero, map_zero, zero_mul, mul_zero, add_zero]
      rw [cf_eq_zero d a (K - 2 + 1) (by omega), cf_eq_zero d a (K - 2 + 1 + 1) (by omega)]
      simp only [mul_zero, Int.cast_zero, map_zero, zero_mul, add_zero]
      refine sum_congr rfl fun i _ => ?_
      simp only [Int.cast_mul, map_mul, add_tsub_cancel_right]
      ring
    rw [e1, e2, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [cf, Int.cast_add, map_add, add_mul]

end LeapsInBounds.Proofs.DegreeDiameterDamerell
