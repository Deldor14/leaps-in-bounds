module

public import LeapsInBounds.Statements.IsoscelesSet
import LeapsInBounds.Proofs.IsoscelesPlane.Yoo

/-! Kelly's upper bound for planar isosceles sets. This adapter applies
Eonwoo Yoo's `OMA.E503R2.ncard_le_six` to the underlying set of a finset. -/

namespace LeapsInBounds.Proofs.IsoscelesPlane

/-- At most six points in the Euclidean plane can form an isosceles set. -/
public theorem upper_two : IsoscelesSet.UpperBound 2 6 := by
  intro s hs
  rcases s.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  have hset : (s : Set (EuclideanSpace ℝ (Fin 2))).IsIsosceles := by
    refine ⟨⟨⟨p,hp⟩⟩, ?_⟩
    intro x hx y hy z hz hxy hyz hxz
    rcases hs x hx y hy z hz hxy hxz hyz with h | h | h
    · exact Or.inr (Or.inr ((dist_comm z x).trans h.symm))
    · exact Or.inl ((dist_comm x y).trans h)
    · exact Or.inr (Or.inl ((dist_comm y z).trans h.symm))
  simpa only [Set.ncard_coe_finset] using OMA.E503R2.ncard_le_six hset

end LeapsInBounds.Proofs.IsoscelesPlane
