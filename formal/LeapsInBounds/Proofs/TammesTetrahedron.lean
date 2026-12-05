module

public import LeapsInBounds.Statements.Tammes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# The tetrahedral upper bound for the Tammes problem

For four unit vectors some inner product is at least `-1/3`, by expanding
the squared norm of their sum. The exact angular bound is `arccos (-1/3)`.
The rational upper enclosure in degrees is proved with the alternating sine
series. Leaps in Bounds attributes the upper bound to L. Fejes Tóth (1942).
-/

namespace LeapsInBounds.Proofs.TammesTetrahedron

open Real InnerProductGeometry Finset
open scoped RealInnerProductSpace Nat

/-- The simplex bound on an off-diagonal inner product of `n+2` unit vectors. -/
public theorem simplex_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin (n + 2) → E) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ -1 / (n + 1 : ℝ) ≤ ⟪x i, x j⟫ := by
  by_contra! h
  have row (i : Fin (n + 2)) : ∑ j, ⟪x i, x j⟫ < 0 := by
    have hc : (univ.erase i).card = n + 1 := by simp
    have hn : (univ.erase i).Nonempty := card_pos.mp (by omega)
    have hs : ∑ j ∈ univ.erase i, ⟪x i, x j⟫ < ∑ _j ∈ univ.erase i, -1 / (n + 1 : ℝ) :=
      sum_lt_sum_of_nonempty hn fun j hj => h i j (ne_of_mem_erase hj).symm
    rw [← sum_erase_add _ _ (mem_univ i), real_inner_self_eq_norm_sq, hx]
    simp only [sum_const, nsmul_eq_mul, hc, Nat.cast_add, Nat.cast_one] at hs
    have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show ((n : ℝ) + 1) * (-1 / (n + 1)) = -1 by field_simp] at hs
    linarith
  have hs : ∑ i, ∑ j, ⟪x i, x j⟫ < ∑ _i : Fin (n + 2), (0 : ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => row i
  have hz : (0 : ℝ) ≤ ⟪∑ i, x i, ∑ j, x j⟫ := real_inner_self_nonneg
  simp only [sum_inner, inner_sum] at hz
  have neg : ∑ i, ∑ j, ⟪x i, x j⟫ < 0 := by simpa using hs
  rw [Finset.sum_comm] at hz
  exact neg.not_ge hz

/-- The angular simplex bound in radians, before any numerical approximation. -/
public theorem simplex_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin (n + 2) → E) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ angle (x i) (x j) ≤ arccos (-1 / (n + 1 : ℝ)) := by
  obtain ⟨i, j, hij, hip⟩ := simplex_inner x hx
  exact ⟨i, j, hij, by simpa [angle, hx] using arccos_le_arccos hip⟩

/-- Lower enclosures from the even partial sums of the sine series on `[0,1]`. -/
public theorem sine_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (k : ℕ) :
    (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * (t ^ (2 * i + 1) / (2 * i + 1)!)) ≤ sin t := by
  let f (i : ℕ) := t ^ (2 * i + 1) / (2 * i + 1)!
  have dec : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    apply div_le_div₀ (by positivity)
    · exact pow_le_pow_of_le_one ht ht' (by omega)
    · positivity
    · exact_mod_cast Nat.factorial_le (show 2 * i + 1 ≤ 2 * (i + 1) + 1 by omega)
  apply dec.alternating_series_le_tendsto _ k
  simpa [f, mul_div_assoc] using (hasSum_sin t).tendsto_sum_nat

/-- A rational upper enclosure in degrees for the tetrahedral packing angle. -/
public theorem cosine_bound : cos (109.4712206345 * π / 180) ≤ -(1 / 3) := by
  let t : ℝ := 0.339836909454284
  have poly := sine_lower (t := t) (by norm_num [t]) (by norm_num [t]) 3
  have third : 1 / 3 ≤ sin t := le_trans (by norm_num [t, sum_range_succ, Nat.factorial]) poly
  have small : t ≤ (109.4712206345 - 90) * π / 180 := by
    dsimp [t]
    linarith [pi_gt_d20]
  have hs := sin_le_sin_of_le_of_le_pi_div_two (x := t) (y := (109.4712206345 - 90) * π / 180)
    (by dsimp [t]; linarith [pi_pos]) (by linarith [pi_pos]) small
  rw [show 109.4712206345 * π / 180 = π / 2 + (109.4712206345 - 90) * π / 180 by ring,
    Real.cos_add, cos_pi_div_two, sin_pi_div_two]
  linarith

public theorem upper : Tammes.RadicalUpperBound 4 [(218942441269, 1)] 2000000000 := by
  intro b x hx
  obtain ⟨i, j, hij, ha⟩ := simplex_angle (n := 2) x hx.1
  have ha' : angle (x i) (x j) ≤ arccos (-(1 / 3)) := by
    convert ha using 1
    norm_num
  have hc := arccos_le_arccos cosine_bound
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at hc
  suffices b ≤ 109.4712206345 by
    convert this using 1
    norm_num [radical]
  by_contra! h
  have hlt : 109.4712206345 * π / 180 < angle (x i) (x j) := by
    apply lt_of_lt_of_le _ (hx.2 i j hij)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h pi_pos) (by norm_num)
  exact hlt.not_ge (ha'.trans hc)

end LeapsInBounds.Proofs.TammesTetrahedron
