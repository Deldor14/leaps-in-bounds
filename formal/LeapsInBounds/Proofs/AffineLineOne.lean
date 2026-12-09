module

public import LeapsInBounds.Statements.LineArrangement

namespace LeapsInBounds.Proofs.AffineLineOne

open LineArrangement

/-- Every sign occurs as the side of a nondegenerate affine line. -/
public theorem side_surjective (l : Line) : Function.Surjective l.side := by
  intro s
  have realize (t : ℝ) : ∃ p : ℝ × ℝ, l.a * p.1 + l.b * p.2 - l.c = t := by
    rcases l.nondegenerate with ha | hb
    · refine ⟨((t + l.c) / l.a, 0), ?_⟩
      simp [← mul_div_assoc, ha]
    · refine ⟨(0, (t + l.c) / l.b), ?_⟩
      simp [← mul_div_assoc, hb]
  obtain ⟨p, hp⟩ := realize (s : ℝ)
  refine ⟨p, ?_⟩
  rw [Line.side, hp]
  cases s <;> simp

/-- With one coordinate, the covectors are the entire sign space. -/
public theorem covectors_one (A : Arrangement 1) : A.covectors = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨p, hp⟩ := side_surjective (A.line 0) (v 0)
  refine ⟨p, funext fun i => ?_⟩
  simpa only [Subsingleton.elim i (0 : Fin 1)] using hp

public theorem upper : UpperBound 1 1 := by
  intro A _
  refine ⟨0, 1, by decide, Equiv.refl _, fun _ => 1, fun _ => one_ne_zero, ?_⟩
  simp [covectors_one]

end LeapsInBounds.Proofs.AffineLineOne
