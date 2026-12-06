module

public import LeapsInBounds.Proofs.DiskCoveringRotatedPolygon
import Mathlib.Data.Fin.SuccPred

/-! A disk of radius less than one half cannot contain both the origin and a
point on the unit circle. Removing the disk covering the origin therefore
leaves six disks covering the whole circle. -/

namespace LeapsInBounds.Proofs.DiskCoveringSeven

open DiskCovering

/-- At least radius 1/2 is needed to cover the unit disk with seven disks. -/
public theorem lower_seven : RadicalLowerBound 7 [(1, 1)] 2 := by
  intro r c hc
  rw [show radical [(1, 1)] 2 = 1/2 by simp [radical]]
  by_contra! small
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc (Metric.mem_closedBall_self zero_le_one))
  let rest (k : Fin 6) := c (i.succAbove k)
  have covers : Metric.sphere (0 : Plane) 1 ⊆ ⋃ k, Metric.closedBall (rest k) r := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hc (Metric.sphere_subset_closedBall hx))
    have hji : j ≠ i := by
      rintro rfl
      have far := Metric.mem_sphere.mp hx
      have between := dist_triangle_right x (0 : Plane) (c j)
      linarith [Metric.mem_closedBall.mp hi, Metric.mem_closedBall.mp hj]
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hji
    exact Set.mem_iUnion.mpr ⟨k,by simpa only [rest,hk] using hj⟩
  have bound := DiskCoveringRotatedPolygon.boundary_lower (by decide : 2 ≤ 6) rest covers
  norm_num [Real.sin_pi_div_six] at bound
  linarith

end LeapsInBounds.Proofs.DiskCoveringSeven
