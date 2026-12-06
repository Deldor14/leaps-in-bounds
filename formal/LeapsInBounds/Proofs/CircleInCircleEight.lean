module

public import LeapsInBounds.Proofs.CircleInCircleSix
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic

/-!
# Eight unit disks in a circle

Pirl established this optimum in 1969 (Math. Nachr. 40, 111–124).
Write ρ for the largest allowed center radius. Below the asserted container
radius two centers cannot both lie inside radius ρ/3. Seven centers therefore
remain in the outer annulus, where the closest-direction bound is sharp.
-/

namespace LeapsInBounds.Proofs.CircleInCircleEight

open Real CircleInCircle CircleInCircleBasic CircleInCircleSix

private noncomputable def poly (x : ℝ) := 8*x^3 + 4*x^2 - 4*x - 1

private theorem poly_increasing {x y : ℝ} (hx : 1/2 ≤ x) (h : x < y) : poly x < poly y := by
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have factor : 0 < 8*(x^2 + x*y + y^2) + 4*(x+y)-4 := by
    nlinarith only [hx, h, sq_pos_of_pos x0, mul_pos x0 y0, sq_pos_of_pos y0]
  unfold poly
  nlinarith only [mul_pos (sub_pos.mpr h) factor]

private theorem cos_seventh_bounds :
    6234898018587335/10000000000000000 ≤ cos (2*π/7) ∧ cos (2*π/7) ≤ 2/3 := by
  let a := 2*π/7
  have h0 : 1/2 ≤ cos a := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by dsimp [a]; positivity) (by linarith [pi_pos])
      (by dsimp [a]; linarith [pi_pos])
  have h1 : cos a < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by dsimp [a]; linarith [pi_pos])
      (by dsimp [a]; positivity)
  have he : cos (4*a) = cos (3*a) := by
    rw [show 4*a = 2*π-3*a by dsimp [a]; ring, cos_two_pi_sub]
  rw [show 4*a=2*(2*a) by ring, cos_two_mul, cos_two_mul, cos_three_mul] at he
  have zero : (cos a-1)*poly (cos a) = 0 := by dsimp [poly]; linarith only [he]
  have root := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr h1.ne)
  change _ ≤ cos a ∧ cos a ≤ _
  constructor
  · by_contra! h
    have := poly_increasing h0 h
    rw [root] at this
    norm_num [poly] at this
  · by_contra! h
    have := poly_increasing (by norm_num : (1:ℝ)/2 ≤ 2/3) h
    rw [root] at this
    norm_num [poly] at this

private theorem half_angle : 2*(sin (π/7))^2 = 1-cos (2*π/7) := by
  rw [show 2*π/7 = 2*(π/7) by ring, cos_two_mul]
  linarith [sin_sq_add_cos_sq (π/7)]

private theorem sine_pos : 0 < sin (π/7) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

/-- Pirl's exact lower bound for eight enclosed unit disks. -/
public theorem lower_eight_exact : LowerBound 8 (1 + 1 / sin (π/7)) := by
  intro R c hc
  by_contra! small
  let ρ := R-1
  have nonneg : 0 ≤ ρ := sub_nonneg.mpr (center_norm_sq (hc.2.1 0)).1
  have reach (i : Fin 8) : ‖c i‖ ≤ ρ :=
    (sq_le_sq₀ (norm_nonneg _) nonneg).mp ((plane_norm_sq _).le.trans (center_norm_sq (hc.2.1 i)).2)
  have scales : ρ * sin (π/7) < 1 :=
    (lt_div_iff₀ sine_pos).mp (by dsimp [ρ]; linarith)
  have third : (1:ℝ)/3 ≤ sin (π/7) := by
    apply (sq_le_sq₀ (by norm_num) sine_pos.le).mp
    nlinarith only [half_angle, cos_seventh_bounds.2]
  have radii : ρ/3 < 1 := by nlinarith only [scales, mul_nonneg nonneg (sub_nonneg.mpr third)]
  have except : ∃ t : Fin 8, ∀ j, j ≠ t → ρ/3 ≤ ‖c j‖ := by
    by_cases inner : ∃ i, ‖c i‖ < ρ/3
    · obtain ⟨i,hi⟩ := inner
      refine ⟨i, fun j hji => ?_⟩
      have sep := (disjoint_ball_ball_iff one_pos one_pos).mp (hc.2.2 i j hji.symm)
      have triangle := dist_triangle_right (c i) (c j) 0
      simp only [dist_zero_right] at triangle
      linarith
    · push Not at inner
      exact ⟨0,fun j _ => inner j⟩
  obtain ⟨t,outer⟩ := except
  let d (i : Fin 7) := c (t.succAbove i)
  have packed : IsPacking R d :=
    ⟨hc.1, fun i => hc.2.1 _, fun i j hij =>
      hc.2.2 _ _ ((Fin.succAbove_right_injective (p := t)).ne hij)⟩
  have radial (i j : Fin 7) : 0 ≤ (1-2*cos (2*π/7))*‖d j‖ + ‖d i‖ := by
    have lo : ρ/3 ≤ ‖d i‖ := outer _ (Fin.succAbove_ne _ _)
    have hi : ‖d j‖ ≤ ρ := reach _
    nlinarith only [lo, hi,
      mul_nonneg (sub_nonneg.mpr cos_seventh_bounds.2) (norm_nonneg (d j))]
  have sep := annulus_separation (k := 5) packed (cos_le_one _) (by norm_num) radial
  change 4 ≤ (2-2*cos (2*π/7))*ρ^2 at sep
  rw [show 2-2*cos (2*π/7) = 4*(sin (π/7))^2 by linarith only [half_angle]] at sep
  have impossible := (sq_lt_sq₀ (mul_nonneg nonneg sine_pos.le) zero_le_one).mpr scales
  nlinarith only [impossible, sep]

/-- Certified downward rounding to twelve decimal places for the radical-valued registry. -/
public theorem lower_eight : RadicalLowerBound 8 [(1652382435481, 1)] 500000000000 := by
  intro R c hc
  have exactBound := lower_eight_exact R c hc
  have scale : (1152382435481/500000000000 : ℝ)*sin (π/7) ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) sine_pos.le) zero_le_one).mp
    nlinarith only [half_angle, cos_seventh_bounds.1]
  have frac := (le_div_iff₀ sine_pos).mpr scale
  norm_num [radical]
  linarith

end LeapsInBounds.Proofs.CircleInCircleEight
