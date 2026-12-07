module

public import LeapsInBounds.Statements.SphericalCovering
public import LeapsInBounds.Proofs.TammesTetrahedron
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-!
# Four equal spherical caps

Leaps in Bounds attributes the tetrahedral covering bound to L. Fejes Tóth
(1943). In affine coordinates of the origin pick a vertex with weight at most
one quarter. A normal to its opposite face then has inner product at most one
third with every center. No positivity of the affine coordinates is required.
-/

namespace LeapsInBounds.Proofs.SphericalCoveringTetrahedron

open Real InnerProductGeometry SphericalCovering Finset Set
open scoped RealInnerProductSpace InnerProductSpace

/-- Orient a unit normal to the affine span so that `z` is on its lower side. -/
private theorem normal {ι : Type*} (p : ι → Space) (i : ι) (z : Space)
    (h : vectorSpan ℝ (range p) ≠ ⊤) :
    ∃ (y : Space) (t : ℝ), ‖y‖ = 1 ∧ (∀ j, ⟪p j, y⟫ = t) ∧ ⟪z, y⟫ ≤ t := by
  let S := vectorSpan ℝ (range p)
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (S.orthogonal_eq_bot_iff.not.mpr h)
  let u := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hne
  have huS : u ∈ Sᗮ := Sᗮ.smul_mem _ hv
  have eq (j : ι) : ⟪p j, u⟫ = ⟪p i, u⟫ := by
    have mem : p j - p i ∈ S := vsub_mem_vectorSpan ℝ (mem_range_self j) (mem_range_self i)
    simpa [inner_sub_left, sub_eq_zero] using (S.mem_orthogonal u).mp huS _ mem
  by_cases hz : ⟪z, u⟫ ≤ ⟪p i, u⟫
  · exact ⟨u, _, hu, eq, hz⟩
  · exact ⟨-u, -⟪p i, u⟫, by simpa using hu, fun j => by simp [eq j],
      by simpa using (le_of_not_ge hz : ⟪p i, u⟫ ≤ ⟪z, u⟫)⟩

/-- Some unit direction has inner product at most `1/3` with each of four unit centers. -/
public theorem exists_poorly_covered_direction (x : Fin 4 → Space) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ y : Space, ‖y‖ = 1 ∧ ∀ j, ⟪x j, y⟫ ≤ 1 / 3 := by
  classical
  by_cases h0 : (0 : Space) ∈ affineSpan ℝ (range x)
  · obtain ⟨w, hw, hwx⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype h0
    rw [univ.affineCombination_eq_linear_combination x w hw] at hwx
    obtain ⟨i, hi⟩ : ∃ i, w i ≤ 1 / 4 := by
      by_contra! h
      have hh := sum_lt_sum_of_nonempty univ_nonempty fun j _ => h j
      norm_num [hw] at hh
    let face (j : Fin 3) := x (i.succAbove j)
    have hdim := finrank_vectorSpan_range_le ℝ face (n := 2) (by decide)
    have hproper : vectorSpan ℝ (range face) ≠ ⊤ := by
      intro htop
      rw [htop] at hdim
      norm_num at hdim
    obtain ⟨u, t, hu, hface, hd⟩ := normal face 0 (x i) hproper
    have others (j : Fin 4) (hji : j ≠ i) : ⟪x j, u⟫ = t := by
      exact i.succAboveCases (by simp) (fun k _ => hface k) j hji
    have row (j : Fin 4) : w j * ⟪x j, u⟫ =
        w j * t + if i = j then w i * (⟪x i, u⟫ - t) else 0 := by
      by_cases hj : i = j
      · subst j
        simp
        ring
      · simp [hj, others j (Ne.symm hj)]
    have balance := congrArg (fun v : Space => ⟪v, u⟫) hwx
    simp only [inner_zero_left, sum_inner, real_inner_smul_left] at balance
    simp_rw [row] at balance
    simp [sum_add_distrib, ← sum_mul, hw] at balance
    have hdlo : -1 ≤ ⟪x i, u⟫ := by
      have h := (abs_le.mp (abs_real_inner_le_norm (x i) u)).1
      simpa [hx, hu] using h
    have ht : t ≤ 1 / 3 := by
      nlinarith only [balance, hdlo, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hd)]
    refine ⟨u, hu, fun j => ?_⟩
    by_cases hj : j = i
    · simpa [hj] using hd.trans ht
    · simpa [others j hj] using ht
  · have hproper : vectorSpan ℝ (range x) ≠ ⊤ := by
      intro hs
      apply h0
      rw [(AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Space Space).mpr hs]
      trivial
    obtain ⟨u, t, hu, heq, hz⟩ := normal x 0 0 hproper
    simp only [inner_zero_left] at hz
    refine ⟨-u, by simpa using hu, fun j => ?_⟩
    simp only [inner_neg_right, heq]
    linarith

public theorem lower : SphericalCovering.RadicalLowerBound 4 [(141057558731, 1)] 2000000000 := by
  intro b x hx
  obtain ⟨y, hy, h⟩ := exists_poorly_covered_direction x hx.1
  obtain ⟨i, hi⟩ := hx.2 y hy
  have hcos : cos (70.5287793655 * π / 180) ≥ 1 / 3 := by
    rw [show 70.5287793655 * π / 180 = π - 109.4712206345 * π / 180 by ring, cos_pi_sub]
    linarith [TammesTetrahedron.cosine_bound]
  have hc : cos (angle (x i) y) ≤ cos (70.5287793655 * π / 180) := by
    rw [cos_angle, hx.1, hy, one_mul, div_one]
    exact (h i).trans hcos
  have ha := arccos_le_arccos hc
  rw [arccos_cos (by positivity) (by linarith [pi_pos]), arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] at ha
  suffices 70.5287793655 ≤ b by
    convert this using 1
    norm_num [radical]
  by_contra! hlt
  exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt pi_pos) (by norm_num : (0 : ℝ) < 180)).not_ge
    (ha.trans hi)

end LeapsInBounds.Proofs.SphericalCoveringTetrahedron
