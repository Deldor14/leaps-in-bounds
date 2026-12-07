module

public import LeapsInBounds.Statements.Tammes
import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith

/-!
# The right-angle upper bound for five points on the sphere

The registry credits Tammes (1930) with the five-point bound. We use Radon's
theorem to prove the dimension-independent fact behind the bound: a family
of vectors with pairwise strictly negative inner products is affinely
independent. Five such vectors cannot lie in three-dimensional space.
-/

namespace LeapsInBounds.Proofs.TammesOrthoplex

open Set Real InnerProductGeometry
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem inner_neg_on_hull (x : E) {S : Set E}
    (h : ∀ y ∈ S, ⟪x, y⟫ < 0) : ∀ y ∈ convexHull ℝ S, ⟪x, y⟫ < 0 := by
  intro y hy
  refine convexHull_min (t := {z | ⟪x, z⟫ < 0}) (fun z hz => h z hz) ?_ hy
  exact convex_halfSpace_lt ⟨fun u v => inner_add_right _ _ _, fun r u => real_inner_smul_right _ _ _⟩ 0

/-- Pairwise obtuse vectors form an affinely independent family. -/
public theorem affineIndependent_of_pairwise_inner_neg {ι : Type*} (x : ι → E)
    (h : ∀ i j, i ≠ j → ⟪x i, x j⟫ < 0) : AffineIndependent ℝ x := by
  by_contra dep
  obtain ⟨I, p, hp, hpc⟩ := Convex.radon_partition dep
  have neg (i : ι) (hi : i ∈ I) : ⟪x i, p⟫ < 0 := by
    refine inner_neg_on_hull (x i) ?_ p hpc
    rintro _ ⟨j, hj, rfl⟩
    exact h i j (fun eq => hj (eq ▸ hi))
  have impossible : ⟪p, p⟫ < 0 := by
    refine inner_neg_on_hull p ?_ p hp
    rintro _ ⟨i, hi, rfl⟩
    rw [real_inner_comm]
    exact neg i hi
  exact (not_lt_of_ge real_inner_self_nonneg) impossible

/-- A separation exceeding a right angle makes the five vectors pairwise obtuse. -/
public theorem five_upper : Tammes.UpperBound 5 90 := by
  intro b x hx
  by_contra! hb
  have sep : π / 2 < b * π / 180 := by
    have := mul_pos (sub_pos.mpr hb) pi_pos
    linarith
  have ind := affineIndependent_of_pairwise_inner_neg x fun i j h =>
    inner_neg_iff_pi_div_two_lt_angle.mpr (sep.trans_le (hx.2 i j h))
  have dim : Module.finrank ℝ (vectorSpan ℝ (range x)) ≤ 3 := by
    simpa using Submodule.finrank_le (vectorSpan ℝ (range x))
  exact ((finrank_vectorSpan_le_iff_not_affineIndependent ℝ x (n := 3) (by decide)).mp dim) ind

/-- Restricting to five points yields the same upper bound for any larger family. -/
public theorem right_angle_of_five_le {n : ℕ} (hn : 5 ≤ n) : Tammes.UpperBound n 90 := by
  intro b x hx
  let e := Fin.castLEEmb hn
  exact five_upper b (x ∘ e) ⟨fun i => hx.1 (e i), fun i j h => hx.2 _ _ (e.injective.ne h)⟩

public theorem upper : Tammes.RadicalUpperBound 5 [(90, 1)] 1 := by
  simpa [Tammes.RadicalUpperBound, radical] using five_upper

end LeapsInBounds.Proofs.TammesOrthoplex
