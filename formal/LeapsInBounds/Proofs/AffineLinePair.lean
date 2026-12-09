module

public import LeapsInBounds.Statements.LineArrangement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace LeapsInBounds.Proofs.AffineLinePair

open LineArrangement

private noncomputable def value (l : Line) (p : ℝ × ℝ) : ℝ :=
  l.a * p.1 + l.b * p.2 - l.c

private theorem side_zero_iff (l : Line) (p : ℝ × ℝ) :
    l.side p = 0 ↔ value l p = 0 := sign_eq_zero_iff

private def point (o u v : ℝ × ℝ) (s t : ℝ) : ℝ × ℝ :=
  (o.1 + s * (u.1 - o.1) + t * (v.1 - o.1),
   o.2 + s * (u.2 - o.2) + t * (v.2 - o.2))

private theorem value_point (l : Line) (o u v : ℝ × ℝ) (s t : ℝ) :
    value l (point o u v s t) =
      value l o + s * (value l u - value l o) + t * (value l v - value l o) := by
  unfold value point
  ring

/-- Two distinct intersecting lines realize every ordered pair of signs. -/
public theorem covectors_of_intersect (A : Arrangement 2)
    (h : ∃ o, (A.line 0).side o = 0 ∧ (A.line 1).side o = 0) :
    A.covectors = Set.univ := by
  obtain ⟨o, ho₀, ho₁⟩ := h
  obtain ⟨u, hu₁, hu₀⟩ := A.distinct 1 0 (by decide)
  obtain ⟨v, hv₀, hv₁⟩ := A.distinct 0 1 (by decide)
  simp only [ne_eq, side_zero_iff] at ho₀ ho₁ hu₁ hu₀ hv₀ hv₁
  apply Set.eq_univ_of_forall
  intro w
  let s := (w 0 : ℝ) / value (A.line 0) u
  let t := (w 1 : ℝ) / value (A.line 1) v
  refine ⟨point o u v s t, funext fun i => ?_⟩
  change SignType.sign (value (A.line i) _) = w i
  fin_cases i
  · simp [value_point, ho₀, hv₀, s, hu₀]
    cases w 0 <;> simp
  · simp [value_point, ho₁, hu₁, t, hv₁]
    cases w 1 <;> simp

public theorem upper : GeneralUpperBound 2 1 := by
  intro A h
  have full (j) := covectors_of_intersect (A j) ((h j).1 0 1 (by decide))
  refine ⟨0, 1, by decide, Equiv.refl _, fun _ => 1, fun _ => one_ne_zero, ?_⟩
  simp [full]

end LeapsInBounds.Proofs.AffineLinePair
