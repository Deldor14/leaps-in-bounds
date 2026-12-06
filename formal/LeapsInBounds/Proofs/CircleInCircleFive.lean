module

public import LeapsInBounds.Proofs.CircleInCircleSix
import Mathlib.Tactic

/-! Graham's closest-direction argument gives the trigonometric optimum for
five disks. The registry encodes sums of square roots of integers, so its
certificate records a separately proved downward rounding of the exact bound. -/

namespace LeapsInBounds.Proofs.CircleInCircleFive

open Real CircleInCircle CircleInCircleBasic

private theorem sin_pos_fifth : 0 < sin (π/5) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

/-- Exact lower bound for five packed unit disks. -/
public theorem lower_five_exact : LowerBound 5 (1 + 1 / sin (π/5)) := by
  intro R c hc
  have hR := (center_norm_sq (hc.2.1 0)).1
  have hg : cos (2*π/5) ≤ 1/2 := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (by linarith [pi_pos])
  have sep := CircleInCircleSix.packing_separation (k := 3) hc hg (by norm_num)
  have chord : 2 - 2*cos (2*π/5) = 4*(sin (π/5))^2 := by
    rw [show 2*π/5 = 2*(π/5) by ring, cos_two_mul]
    linarith [sin_sq_add_cos_sq (π/5)]
  rw [chord] at sep
  have unit : (1:ℝ) ≤ sin (π/5)*(R-1) :=
    (sq_le_sq₀ zero_le_one (mul_nonneg sin_pos_fifth.le (by linarith))).mp (by nlinarith only [sep])
  have recip : 1 / sin (π/5) ≤ R-1 := (div_le_iff₀ sin_pos_fifth).mpr (by linarith)
  linarith

/-- A lower bound rounded down to twelve decimal places for the radical-valued registry. -/
public theorem lower_five : RadicalLowerBound 5 [(42207837761, 1)] 15625000000 := by
  intro R c hc
  have exactBound := lower_five_exact R c hc
  have gold : (2236067977499789 : ℝ)/1000000000000000 ≤ √5 := by
    apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have trig : sin (π/5)^2 = (5-√5)/8 := by
    have trig := sin_sq_add_cos_sq (π/5)
    rw [cos_pi_div_five] at trig
    nlinarith only [trig, sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have scale : (26582837761/15625000000 : ℝ) * sin (π/5) ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) sin_pos_fifth.le) zero_le_one).mp
    nlinarith only [trig, gold]
  have frac := (le_div_iff₀ sin_pos_fifth).mpr scale
  norm_num [radical]
  linarith

end LeapsInBounds.Proofs.CircleInCircleFive
