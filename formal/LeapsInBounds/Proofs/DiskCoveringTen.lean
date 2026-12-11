module

public import LeapsInBounds.Proofs.DiskCoveringRing
import Mathlib.Tactic

/-! # A rational upper certificate for the ten-disk covering -/

namespace LeapsInBounds.Proofs.DiskCoveringTen

open Real DiskCovering DiskCoveringRing

private theorem radius_le : 1 / (1 + 2*cos (2*(π/9))) ≤ (98732711:ℝ)/250000000 := by
  let x := 2*(π/9)
  let t := 2*cos x
  have hx : 0 < x := by dsimp [x]; positivity
  have hx3 : x ≤ π/3 := by dsimp [x]; linarith [pi_pos]
  have low : 1 ≤ t := by
    have e := cos_le_cos_of_nonneg_of_le_pi hx.le (show π/3 ≤ π by linarith [pi_pos]) hx3
    rw [cos_pi_div_three] at e
    dsimp [t]; linarith
  have trace : cos (3*x) = -(1/2 : ℝ) := by
    rw [show 3*x = π - π/3 by dsimp [x]; ring, cos_pi_sub, cos_pi_div_three]
  rw [cos_three_mul] at trace
  have equation : t^3 - 3*t + 1 = 0 := by
    dsimp [t]; linear_combination 2 * trace
  let b : ℝ := 250000000/98732711 - 1
  have bound : b ≤ t := by
    by_contra! h
    have pos : 0 < t^2 + t*b + b^2 - 3 := by
      dsimp [b]; nlinarith only [low, sq_nonneg (t-1)]
    have sign := mul_pos (sub_pos.mpr h) pos
    have left : b^3 - 3*b + 1 < 0 := by norm_num [b]
    nlinarith only [equation, sign, left]
  change 1 / (1 + t) ≤ _
  apply (div_le_iff₀ (by linarith : 0 < 1+t)).mpr
  dsimp [b] at bound
  linarith only [bound]

/-- Outward rational bound for the regular nine-site ring and central disk. -/
public theorem upper : RadicalUpperBound 10 [(98732711,1)] 250000000 := by
  apply ring_upper_of_le (m := 9) (by decide)
  simpa [radical] using radius_le

end LeapsInBounds.Proofs.DiskCoveringTen
