module

public import LeapsInBounds.Proofs.EquiangularLines.LeapsCertificates

/-!
# Equiangular lines with common absolute inner product one third

We use the pivot projection of Glazyrin and Yu, as formalized in
`EquiangularLines.GlazyrinYu`. In projected dimension 14 the normalized
cubic Gegenbauer polynomial takes the same value, −1/26, at both possible
inner products. The polynomial alone therefore bounds the projected set by 27.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.EquiangularLines

/-- In dimensions at most 15, at most 28 lines can have common absolute
inner product 1/3. Project from one of the vectors after embedding in ℝ¹⁵. -/
theorem thirdAngle_le_28 {d : ℕ} (hd : d ≤ 15) : FixedAngleUpperBound (1 / 3) d 28 := by
  intro m x hx
  cases m with
  | zero => decide
  | succ n =>
    have h := pivot_projection_bound (d := 15) (a := 1 / 3) (c1 := 0) (c3 := 26)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [gegenbauerP1, gegenbauerP3]) (by norm_num [gegenbauerP1, gegenbauerP3])
      _ (embedVec_isEquiangularWith hd hx)
    have hn : n ≤ 27 := by exact_mod_cast (show (n : ℝ) ≤ 27 by linarith)
    omega

/-- Combine the cubic test at reciprocal angle 3 with the classical relative
bound at all larger odd reciprocal angles. -/
theorem upper_of_third_and_relative {d b : ℕ} (hd : 1 ≤ d) (h15 : d ≤ 15)
    (hsmall : 2 * d ≤ b) (hthird : 28 ≤ b) (hrel : d * 24 / (25 - d) ≤ b) :
    LeapsInBounds.EquiangularLines.UpperBound d b := by
  apply to_leaps_upper
  refine upperBound_via_neumann hd hsmall fun q hq hodd => ?_
  by_cases h : q = 3
  · subst q
    exact fun m x hx => (thirdAngle_le_28 h15 m x hx).trans hthird
  · obtain ⟨k, hk⟩ := hodd
    exact relative_bound_mono_nat hd (by decide : 2 ≤ 5) (by omega) (by omega) hrel

theorem upper_twelve : LeapsInBounds.EquiangularLines.UpperBound 12 28 :=
  upper_of_third_and_relative (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_thirteen : LeapsInBounds.EquiangularLines.UpperBound 13 28 :=
  upper_of_third_and_relative (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_fifteen : LeapsInBounds.EquiangularLines.UpperBound 15 36 :=
  upper_of_third_and_relative (by decide) (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.EquiangularLines
