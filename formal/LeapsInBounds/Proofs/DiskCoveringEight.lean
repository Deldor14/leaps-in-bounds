module

public import LeapsInBounds.Proofs.DiskCoveringRing
import Mathlib.Tactic

/-! # A rational upper certificate for the eight-disk covering -/

namespace LeapsInBounds.Proofs.DiskCoveringEight

open Real DiskCovering DiskCoveringRing

private theorem radius_le : 1 / (1 + 2*cos (2*(π/7))) ≤ (111260467:ℝ)/250000000 := by
  let x := 2*(π/7)
  let t := 2*cos x
  have hx : 0 < x := by dsimp [x]; positivity
  have hx3 : x ≤ π/3 := by dsimp [x]; linarith [pi_pos]
  have low : 1 ≤ t := by
    have e := cos_le_cos_of_nonneg_of_le_pi hx.le (show π/3 ≤ π by linarith [pi_pos]) hx3
    rw [cos_pi_div_three] at e
    dsimp [t]; linarith
  have small : t < 2 := by
    have e := cos_lt_cos_of_nonneg_of_le_pi le_rfl (show x ≤ π by linarith [pi_pos]) hx
    rw [cos_zero] at e
    dsimp [t]; linarith
  have trace : cos (2 * (2*x)) = cos (3*x) := by
    convert cos_two_pi_sub (3*x) using 2
    dsimp [x]
    ring
  rw [cos_two_mul, cos_two_mul, cos_three_mul] at trace
  have equation : t^3 + t^2 - 2*t - 1 = 0 := by
    have product : (t-2)*(t^3 + t^2 - 2*t - 1) = 0 := by
      dsimp [t]; linear_combination 2 * trace
    exact (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr small.ne)
  let b : ℝ := 250000000/111260467 - 1
  have bound : b ≤ t := by
    by_contra! h
    have pos : 0 < t^2 + t*b + b^2 + t + b - 2 := by
      dsimp [b]; nlinarith only [low, sq_nonneg t]
    have sign := mul_pos (sub_pos.mpr h) pos
    have left : b^3 + b^2 - 2*b - 1 < 0 := by norm_num [b]
    nlinarith only [equation, sign, left]
  change 1 / (1 + t) ≤ _
  apply (div_le_iff₀ (by linarith : 0 < 1+t)).mpr
  dsimp [b] at bound
  linarith only [bound]

/-- Outward rational bound for the regular seven-site ring and central disk. -/
public theorem upper : RadicalUpperBound 8 [(111260467,1)] 250000000 := by
  obtain ⟨c, hc⟩ := ring_upper (m := 7) (by decide)
  refine ⟨c, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hp)
  apply Set.mem_iUnion.mpr
  refine ⟨i, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hi).trans ?_)⟩
  simpa [radical] using radius_le

end LeapsInBounds.Proofs.DiskCoveringEight
