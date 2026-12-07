module

public import LeapsInBounds.Statements.EquiangularLines
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Six equiangular lines in three dimensions

The antipodal pairs of vertices of the regular icosahedron give these six
lines. Take one representative from each pair. The unnormalized squared
lengths are `1 + φ²` and the off-diagonal inner products are `±φ`, where
`φ² = φ + 1`. The construction is recorded by Haantjes (1948).
-/

namespace LeapsInBounds.Proofs.EquiangularIcosahedron

open RealInnerProductSpace
open scoped goldenRatio

private abbrev V := EuclideanSpace ℝ (Fin 3)

private noncomputable def coords : Fin 6 → Fin 3 → ℝ :=
  ![![0, 1, φ], ![0, -1, φ], ![1, φ, 0], ![-1, φ, 0], ![φ, 0, 1], ![φ, 0, -1]]

private noncomputable def v (i : Fin 6) : V := WithLp.toLp 2 (coords i)

private lemma norm_vertex (i : Fin 6) : ‖v i‖ = Real.sqrt (1 + φ ^ 2) := by
  apply (Real.sqrt_sq (norm_nonneg (v i))).symm.trans
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  fin_cases i <;> norm_num [v, coords] <;> ring

private lemma inner_vertex {i j : Fin 6} (h : i ≠ j) :
    ⟪v i, v j⟫ = φ ∨ ⟪v i, v j⟫ = -φ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    norm_num [v, coords, dotProduct, Fin.sum_univ_three, ← sq, Real.goldenRatio_sq] at *

/-- The six antipodal vertex pairs of the icosahedron give six equiangular lines. -/
public theorem lower : EquiangularLines.LowerBound 3 6 := by
  let r := Real.sqrt (1 + φ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 1 + φ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨fun i => r⁻¹ • v i, ?_, r⁻¹ * (r⁻¹ * φ), ?_, ?_⟩
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), norm_vertex]
    change r⁻¹ * r = 1
    exact inv_mul_cancel₀ hr.ne'
  · have hφ : φ < r ^ 2 := by rw [hr2, Real.goldenRatio_sq]; linarith
    calc
      r⁻¹ * (r⁻¹ * φ) = φ / r ^ 2 := by ring
      _ < 1 := (div_lt_one (sq_pos_of_pos hr)).mpr hφ
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right]
    rcases inner_vertex hij with h | h <;> rw [h] <;>
      simp [abs_mul, abs_of_pos (inv_pos.mpr hr), abs_of_pos Real.goldenRatio_pos]

end LeapsInBounds.Proofs.EquiangularIcosahedron
