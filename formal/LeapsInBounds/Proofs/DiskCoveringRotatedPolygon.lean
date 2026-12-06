module

public import LeapsInBounds.Statements.DiskCovering
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# A boundary obstruction for covering the unit disk

Rotate an inscribed regular n-gon so the first center points toward the
midpoint of a gap. Each vertex is at least sin(π/n) from that center and
the distance between any two vertices is at least 2 sin(π/n). Thus disks
of smaller radius would have to assign the n vertices to distinct centers
while avoiding the first center. For the related three-disk theorem in
strictly convex normed planes, see Martini and Spirova (2009), Theorem 3.1.
-/

namespace LeapsInBounds.Proofs.DiskCoveringRotatedPolygon

open Real DiskCovering

private noncomputable def polar (r a : ℝ) : Plane := !₂[r * cos a, r * sin a]

private theorem sq_chord (r a s b : ℝ) :
    dist (polar r a) (polar s b) ^ 2 = r^2 + s^2 - 2*r*s*cos (a-b) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [polar, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
  rw [Real.sq_sqrt (by positivity), Real.cos_sub]
  linear_combination r^2 * Real.cos_sq_add_sin_sq a + s^2 * Real.cos_sq_add_sin_sq b

/-- Monotonicity on either half of the full turn. -/
private theorem cos_le_between {a x : ℝ} (ha : 0 ≤ a) (h₁ : a ≤ x) (h₂ : x ≤ 2*π-a) :
    cos x ≤ cos a := by
  by_cases hx : x ≤ π
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ha hx h₁
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith) (by linarith)

/-- Covering just the unit circle by n disks already requires radius sin(π/n). -/
public theorem boundary_lower {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (c : Fin n → Plane)
    (hc : Metric.sphere (0 : Plane) 1 ⊆ ⋃ i, Metric.closedBall (c i) r) :
    sin (π / n) ≤ r := by
  by_contra! small
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  let δ : ℝ := π / n
  have hδ : 0 < δ := div_pos Real.pi_pos hnpos
  have full : δ * n = π := div_mul_cancel₀ _ hnpos.ne'
  have hsin : 0 ≤ sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ.le
    (by nlinarith only [full, mul_nonneg hδ.le (show 0 ≤ (n:ℝ)-1 by linarith)])
  let first : Fin n := ⟨0,by omega⟩
  let z : ℂ := ⟨c first 0, c first 1⟩
  let t := ‖z‖
  let γ := z.arg
  have center : c first = polar t γ := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact (Complex.norm_mul_cos_arg z).symm
    · exact (Complex.norm_mul_sin_arg z).symm
  let angle (i : Fin n) : ℝ := (2*(i.val:ℝ)+1)*δ
  let v (i : Fin n) := polar 1 (γ+angle i)
  have origin : polar 0 0 = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [polar]
  have on_circle (i : Fin n) : v i ∈ Metric.sphere (0 : Plane) 1 := by
    rw [Metric.mem_sphere, ← origin]
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    change dist (polar 1 (γ + angle i)) (polar 0 0) ^ 2 = 1 ^ 2
    rw [sq_chord]
    norm_num
  choose f covers using fun i => Set.mem_iUnion.mp (hc (on_circle i))
  have covered (i : Fin n) : dist (v i) (c (f i)) ≤ r := Metric.mem_closedBall.mp (covers i)
  have last (i : Fin n) : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have avoids (i : Fin n) : f i ≠ first := by
    intro eq
    have hc' := covered i
    rw [eq,center] at hc'
    have hgap : cos (angle i) ≤ cos δ := by
      apply cos_le_between hδ.le
      · dsimp [angle]; nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hδ.le]
      · dsimp [angle]; nlinarith only [full,mul_nonneg (sub_nonneg.mpr (last i)) hδ.le]
    have far : sin δ ≤ dist (v i) (polar t γ) := by
      apply (sq_le_sq₀ hsin dist_nonneg).mp
      change sin δ ^ 2 ≤ dist (polar 1 (γ + angle i)) (polar t γ) ^ 2
      rw [sq_chord, add_sub_cancel_left]
      nlinarith only [sq_nonneg (t-cos δ), mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hgap),
        Real.sin_sq_add_cos_sq δ]
    exact (not_le_of_gt small) (far.trans hc')
  have chord {i j : Fin n} (ij : i < j) : 2*sin δ ≤ dist (v j) (v i) := by
    have apart : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast ij
    have hgap : cos (angle j-angle i) ≤ cos (2*δ) := by
      apply cos_le_between (by linarith)
      · dsimp [angle]; nlinarith only [mul_nonneg (sub_nonneg.mpr apart) hδ.le]
      · dsimp [angle]; nlinarith only [full,mul_nonneg (sub_nonneg.mpr (last j)) hδ.le,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hδ.le]
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    change (2*sin δ)^2 ≤ dist (polar 1 (γ+angle j)) (polar 1 (γ+angle i)) ^ 2
    rw [sq_chord, add_sub_add_left_eq_sub]
    nlinarith only [hgap, Real.cos_two_mul δ, Real.sin_sq_add_cos_sq δ]
  have different {i j : Fin n} (ij : i < j) : f i ≠ f j := by
    intro eq
    have di := covered i
    rw [eq] at di
    have dij := dist_triangle_right (v j) (v i) (c (f j))
    linarith [chord ij, covered j]
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (different h e)
    · exact h
    · exact False.elim (different h e.symm)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj first
  exact avoids i hi

/-- Every covering of the unit disk by n disks, n ≥ 2, has radius at least sin(π/n). -/
public theorem polygon_lower {n : ℕ} (hn : 2 ≤ n) : LowerBound n (sin (π / n)) :=
  fun _ c hc => boundary_lower hn c (Metric.sphere_subset_closedBall.trans hc)

/-- The matching lower bound for three disks. -/
public theorem lower_three : RadicalLowerBound 3 [(1,3)] 2 := by
  simpa [RadicalLowerBound, radical, Real.sin_pi_div_three] using polygon_lower (n := 3) (by decide)

end LeapsInBounds.Proofs.DiskCoveringRotatedPolygon
