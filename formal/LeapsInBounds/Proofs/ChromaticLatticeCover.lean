module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ChromaticLatticeCover

open scoped InnerProductSpace

/-- A point in a simplex lies within its enclosing radius of some vertex. -/
public theorem simplex_radius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → E} {w : ι → ℝ} {p o : E} {R : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1) (hp : ∑ i,w i • v i = p)
    (hr : ∀ i, dist o (v i) ≤ R) : ∃ i, dist p (v i) ≤ R := by
  obtain ⟨m,_,hm⟩ := Finset.univ.exists_max_image (fun i => ⟪p-o,v i⟫_ℝ) Finset.univ_nonempty
  have h : ⟪p-o,p⟫_ℝ ≤ ⟪p-o,v m⟫_ℝ := calc
    _ = ∑ i,w i * ⟪p-o,v i⟫_ℝ := by
      simp_rw [← real_inner_smul_right]
      rw [← inner_sum, hp]
    _ ≤ ∑ i,w i * ⟪p-o,v m⟫_ℝ :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (hw i)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have hn := sq_nonneg ‖p-o‖
  rw [norm_sub_sq_real] at hn
  simp only [inner_sub_left, real_inner_self_eq_norm_sq] at h
  have comm : ⟪p,o⟫_ℝ = ⟪o,p⟫_ℝ := real_inner_comm _ _
  refine ⟨m,le_trans ?_ (hr m)⟩
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm, norm_sub_sq_real]
  linarith

end LeapsInBounds.Proofs.ChromaticLatticeCover
