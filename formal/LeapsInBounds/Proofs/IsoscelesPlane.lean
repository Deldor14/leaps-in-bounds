module

public import LeapsInBounds.Statements.IsoscelesSet
public import LeapsInBounds.Proofs.IsoscelesPlane.Yoo

namespace LeapsInBounds.Proofs.IsoscelesPlane

/-- Transfer a set-based cardinality bound to the registry finite-set statement. -/
public theorem of_set_bound {d N : ℕ}
    (upper : ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, A.IsIsosceles → A.ncard ≤ N) :
    IsoscelesSet.UpperBound d N := by
  intro s hs
  rcases s.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  have hset : (s : Set (EuclideanSpace ℝ (Fin d))).IsIsosceles := by
    refine ⟨⟨⟨p,hp⟩⟩, ?_⟩
    intro x hx y hy z hz hxy hyz hxz
    rcases hs x hx y hy z hz hxy hxz hyz with h | h | h
    · exact Or.inr (Or.inr ((dist_comm z x).trans h.symm))
    · exact Or.inl ((dist_comm x y).trans h)
    · exact Or.inr (Or.inl ((dist_comm y z).trans h.symm))
  simpa only [Set.ncard_coe_finset] using upper hset

/-- Kelly's planar upper bound, formalized by Eonwoo Yoo. -/
public theorem upper_two : IsoscelesSet.UpperBound 2 6 := of_set_bound OMA.E503R2.ncard_le_six

end LeapsInBounds.Proofs.IsoscelesPlane
