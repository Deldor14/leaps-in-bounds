module

public import LeapsInBounds.Statements.Tammes
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Linarith

/-!
# The angular separation of three points on a sphere

The registry credits the three-point upper bound to L. Fejes Tóth (1943).
Passing through the antipode of one vector in the angular triangle inequality
shows that the three pairwise angles sum to at most one full turn.
-/

namespace LeapsInBounds.Proofs.TammesThree

open InnerProductGeometry Real

/-- The angular perimeter of any three vectors in a real inner product space is at most `2π`. -/
public theorem angle_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) : angle x y + angle y z + angle x z ≤ 2 * π := by
  have h := angle_le_angle_add_angle x (-y) z
  rw [angle_neg_right, angle_neg_left] at h
  linarith

public theorem upper : Tammes.RadicalUpperBound 3 [(120, 1)] 1 := by
  have bound : Tammes.UpperBound 3 120 := by
    intro b x hx
    apply (mul_le_mul_iff_left₀ pi_pos).mp
    have h01 := hx.2 0 1 (by decide)
    have h12 := hx.2 1 2 (by decide)
    have h02 := hx.2 0 2 (by decide)
    linarith [angle_sum_le (x 0) (x 1) (x 2)]
  simpa [Tammes.RadicalUpperBound, radical] using bound

end LeapsInBounds.Proofs.TammesThree
