module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Squared error estimates for two shifted rounding grids -/

open Finset

namespace LeapsInBounds.Proofs.ChromaticParityGrid

/-- Rounding independently in the integral and half-integral layers leaves
enough room to repair the parity of one coordinate. The absolute errors
in the two layers are `a i` and `1/2 - a i`. -/
public theorem choose_repair {ι : Type*} (A : Finset ι) (ne : A.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ A, 0 ≤ a i ∧ a i ≤ 1/2)
    (tail : ℝ) (htail : tail ≤ 1/2) (hsize : (A.card : ℝ) ≤ 12)
    (budget : (A.card : ℝ)/4 + 2*tail ≤ 3) :
    (∃ j ∈ A, (∑ i ∈ A, (a i)^2) + tail + 1 - 2*a j ≤ 127/64) ∨
    (∃ j ∈ A, (∑ i ∈ A, (1/2-a i)^2) + tail + 2*a j ≤ 127/64) := by
  classical
  by_contra! h
  obtain ⟨first,hfirst⟩ := ne
  let loss (i : ι) := a i * (1/2-a i)
  have nonneg (i) (hi : i ∈ A) : 0 ≤ loss i :=
    mul_nonneg (ha i hi).1 (sub_nonneg.mpr (ha i hi).2)
  have total : (∑ i ∈ A, (a i)^2) + (∑ i ∈ A, (1/2-a i)^2) =
      (A.card : ℝ)/4 - 2*(∑ i ∈ A, loss i) := by
    rw [← sum_add_distrib, Finset.mul_sum]
    rw [show (A.card : ℝ)/4 = ∑ _i ∈ A, (1/4:ℝ) by simp; ring, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [loss]; ring
  by_cases mid : ∃ i ∈ A, 1/8 ≤ a i ∧ a i ≤ 3/8
  · obtain ⟨j,hj,lo,hi⟩ := mid
    have slack := single_le_sum nonneg hj
    have interior : (3:ℝ)/64 ≤ loss j := by
      dsimp [loss]; nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    linarith only [h.1 j hj,h.2 j hj,total,slack,interior,budget]
  by_cases low : ∀ j ∈ A, a j ≤ 1/8
  · have bound : ∑ j ∈ A, (a j)^2 ≤ ∑ _j ∈ A, (1/64 : ℝ) :=
      sum_le_sum (fun j hj => by nlinarith only [sq_le_sq₀ (ha j hj).1 (by norm_num : (0:ℝ) ≤ 1/8) |>.mpr (low j hj)])
    simp only [sum_const,nsmul_eq_mul] at bound
    linarith only [h.1 first hfirst,bound,hsize,htail,(ha first hfirst).1]
  by_cases high : ∀ j ∈ A, 3/8 ≤ a j
  · have bound : ∑ j ∈ A, (1/2-a j)^2 ≤ ∑ _j ∈ A, (1/64 : ℝ) :=
      sum_le_sum (fun j hj => by
        have sq := (sq_le_sq₀ (sub_nonneg.mpr (ha j hj).2) (by norm_num : (0:ℝ) ≤ 1/8)).mpr
          (show 1/2-a j ≤ 1/8 by linarith [high j hj])
        nlinarith only [sq])
    simp only [sum_const,nsmul_eq_mul] at bound
    linarith only [h.2 first hfirst,bound,hsize,htail,(ha first hfirst).2]
  push Not at low high mid
  obtain ⟨j,hj,large⟩ := low
  obtain ⟨k,hk,small⟩ := high
  have large' := mid j hj (le_of_lt large)
  have small' : a k < 1/8 := by
    by_contra! hk'; linarith [mid k hk hk']
  have slack := sum_nonneg nonneg
  linarith only [h.1 j hj,h.2 k hk,total,slack,large',small',budget]

end LeapsInBounds.Proofs.ChromaticParityGrid
