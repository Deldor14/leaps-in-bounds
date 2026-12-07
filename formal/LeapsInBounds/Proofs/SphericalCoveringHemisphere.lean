module

public import LeapsInBounds.Statements.SphericalCovering
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-!
# A hemisphere obstruction to spherical covering

The elementary lower bound for three caps is listed via G. Fejes Tóth,
*Packing and covering* (2017). In dimension at least `n + 1`, take a unit
normal to the first `n` centers and orient it away from the last center.
-/

namespace LeapsInBounds.Proofs.SphericalCoveringHemisphere

open Real InnerProductGeometry Submodule
open scoped RealInnerProductSpace InnerProductSpace

/-- At most as many centers as the dimension lie in a closed hemisphere. -/
public theorem exists_unit_nonpos_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hd : n < Module.finrank ℝ E) (x : Fin (n + 1) → E) :
    ∃ y : E, ‖y‖ = 1 ∧ ∀ i, ⟪x i, y⟫ ≤ 0 := by
  let S := span ℝ (Set.range fun i : Fin n => x i.castSucc)
  have hS : S ≠ ⊤ := by
    intro h
    exact hd.not_ge (by simpa using finrank_le_of_span_eq_top h)
  obtain ⟨v, hv, hne⟩ := exists_mem_ne_zero_of_ne_bot (S.orthogonal_eq_bot_iff.not.mpr hS)
  let u := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hne
  have huS : u ∈ Sᗮ := Sᗮ.smul_mem _ hv
  have hz (i : Fin n) : ⟪x i.castSucc, u⟫ = 0 :=
    (S.mem_orthogonal u).mp huS _ (subset_span ⟨i, rfl⟩)
  by_cases h : ⟪x (Fin.last n), u⟫ ≤ 0
  · exact ⟨u, hu, Fin.lastCases h (fun i => (hz i).le)⟩
  · refine ⟨-u, by simpa using hu, Fin.lastCases ?_ (fun i => ?_)⟩
    · simpa using (le_of_not_ge h : 0 ≤ ⟪x (Fin.last n), u⟫)
    · simp [hz i]

/-- Up to three nonempty caps on the unit sphere require radius at least 90 degrees. -/
public theorem lower_of_lt_three {n : ℕ} (hn : n < 3) :
    SphericalCovering.LowerBound (n + 1) 90 := by
  intro b x hx
  obtain ⟨y, hy, hn⟩ := exists_unit_nonpos_inner (by simpa using hn) x
  obtain ⟨i, hi⟩ := hx.2 y hy
  have h := (inner_nonpos_iff_pi_div_two_le_angle.mp (hn i)).trans hi
  by_contra! hlt
  have := mul_pos (sub_pos.mpr hlt) pi_pos
  linarith

public theorem lower : SphericalCovering.RadicalLowerBound 3 [(90, 1)] 1 := by
  simpa [SphericalCovering.RadicalLowerBound, radical] using lower_of_lt_three (n := 2) (by decide)

end LeapsInBounds.Proofs.SphericalCoveringHemisphere
