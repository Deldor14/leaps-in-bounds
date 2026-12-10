module

public import LeapsInBounds.Statements.DiskCovering
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! # The central disk and regular ring covering

Place one disk at the origin and the other disks at the centers of equal
angular sectors. This gives the construction of D. Nagy (1975) discussed
by G. Fejes Tóth, *Thinnest Covering of a Circle by Eight, Nine, or Ten
Congruent Circles* (2005). The construction works for any ring of at
least four sites. -/

namespace LeapsInBounds.Proofs.DiskCoveringRing

open Real DiskCovering

private noncomputable def polar (r a : ℝ) : Plane := !₂[r * cos a, r * sin a]

/-- The polar distance calculation follows the project's DiskCoveringRotatedPolygon. -/
private theorem sq_chord (r a s b : ℝ) :
    dist (polar r a) (polar s b) ^ 2 = r^2 + s^2 - 2*r*s*cos (a-b) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [polar, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
  rw [Real.sq_sqrt (by positivity), Real.cos_sub]
  linear_combination r^2 * Real.cos_sq_add_sin_sq a + s^2 * Real.cos_sq_add_sin_sq b

private theorem sector_index {u : ℝ} (hu : 0 ≤ u) {m : ℕ} (hm : 0 < m)
    (last : u ≤ m) : ∃ i : Fin m, (i.val : ℝ) ≤ u ∧ u ≤ (i.val : ℝ) + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 0 < m ∧ u ≤ m
    · obtain ⟨i, hi⟩ := ih h.1 h.2
      exact ⟨i.castSucc, hi⟩
    · refine ⟨Fin.last m, ?_, ?_⟩
      · change (m : ℝ) ≤ u
        by_cases hm' : m = 0
        · simpa [hm'] using hu
        · exact le_of_not_ge (fun h' => h ⟨Nat.pos_of_ne_zero hm', h'⟩)
      · simpa using last

private theorem polar_origin : polar 0 0 = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [polar]

/-- A central disk and a regular ring of `m` disks cover the closed unit disk. -/
public theorem ring_upper {m : ℕ} (hm : 4 ≤ m) :
    UpperBound (m + 1) (1 / (1 + 2 * cos (2 * (π / m)))) := by
  let δ := π / m
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hδ : 0 < δ := div_pos pi_pos (by linarith)
  have full : δ * m = π := div_mul_cancel₀ _ (by linarith : (m:ℝ) ≠ 0)
  have quarter : 4 * δ ≤ π := by nlinarith only [full, mul_nonneg hδ.le (sub_nonneg.mpr hmR)]
  have hc : 0 ≤ cos δ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hc2 : 0 ≤ cos (2*δ) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  let r := 1 / (1 + 2 * cos (2*δ))
  have hr : 0 < r := by dsimp [r]; positivity
  have ident : r * (4 * cos δ ^ 2) = 1 + r := by
    have e : r * (1 + 2*cos (2*δ)) = 1 := div_mul_cancel₀ _ (by positivity)
    rw [cos_two_mul] at e
    linarith only [e]
  let s := 2 * r * cos δ
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have scale₁ : 2*s*cos δ = 1+r := by dsimp [s]; linarith only [ident]
  have scale₂ : s^2 = r*(1+r) := by
    dsimp [s]; linear_combination r * ident
  let angle (i : Fin m) : ℝ := -π + (2*(i.val:ℝ)+1)*δ
  let c : Fin (m+1) → Plane := Fin.cons 0 (fun i => polar s (angle i))
  refine ⟨c, ?_⟩
  intro p hp
  let z : ℂ := ⟨p 0, p 1⟩
  let t := ‖z‖
  let a := z.arg
  have hp' : p = polar t a := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact (Complex.norm_mul_cos_arg z).symm
    · exact (Complex.norm_mul_sin_arg z).symm
  have ht : 0 ≤ t := norm_nonneg _
  have radial : dist p 0 = t := by
    apply (sq_eq_sq₀ dist_nonneg ht).mp
    rw [hp', ← polar_origin, sq_chord]
    ring
  have ht1 : t ≤ 1 := radial ▸ Metric.mem_closedBall.mp hp
  apply Set.mem_iUnion.mpr
  by_cases inside : t ≤ r
  · refine ⟨0, Metric.mem_closedBall.mpr ?_⟩
    change dist p 0 ≤ r
    rwa [radial]
  have alo := Complex.neg_pi_lt_arg z
  have ahi := Complex.arg_le_pi z
  have hwidth : 0 < 2 * δ := by positivity
  obtain ⟨i, ilo, ihi⟩ := sector_index (u := (a + π)/(2*δ))
    (div_nonneg (by dsimp [a]; linarith) hwidth.le) (m := m) (by omega)
    ((div_le_iff₀ hwidth).mpr (by dsimp [a]; nlinarith only [full,ahi]))
  replace ilo := (le_div_iff₀ hwidth).mp ilo
  replace ihi := (div_le_iff₀ hwidth).mp ihi
  have angle_gap : |a - angle i| ≤ δ := by
    apply abs_le.mpr
    dsimp [angle]
    constructor <;> linarith only [ilo, ihi]
  have cos_gap : cos δ ≤ cos (a - angle i) := by
    rw [← cos_abs (a - angle i)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) angle_gap
  refine ⟨i.succ, Metric.mem_closedBall.mpr ?_⟩
  change dist p (polar s (angle i)) ≤ r
  apply (sq_le_sq₀ dist_nonneg hr.le).mp
  rw [hp', sq_chord, scale₂]
  have lower := mul_le_mul_of_nonneg_left cos_gap (show 0 ≤ 2*t*s by positivity)
  have product := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge inside))
    (sub_nonpos.mpr ht1)
  nlinarith only [lower, product, congrArg (t * ·) scale₁]

/-- A rounded outer radius preserves the regular-ring covering. -/
public theorem ring_upper_of_le {m : ℕ} (hm : 4 ≤ m) {b : ℝ}
    (hb : 1 / (1 + 2 * cos (2 * (π / m))) ≤ b) : UpperBound (m + 1) b := by
  obtain ⟨c, hc⟩ := ring_upper hm
  refine ⟨c, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hp)
  exact Set.mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hi).trans hb)⟩

end LeapsInBounds.Proofs.DiskCoveringRing
