module

public import LeapsInBounds.Statements.Tammes
import Mathlib.Tactic.Linarith

/-! # The angular separation of two points is at most 180 degrees -/

namespace LeapsInBounds.Proofs.TammesTwo

public theorem upper : Tammes.RadicalUpperBound 2 [(180, 1)] 1 := by
  have bound : Tammes.UpperBound 2 180 := by
    intro b x hx
    have h := (hx.2 0 1 (by decide)).trans (InnerProductGeometry.angle_le_pi _ _)
    apply (mul_le_mul_iff_left₀ Real.pi_pos).mp
    linarith
  simpa [Tammes.RadicalUpperBound, radical] using bound

end LeapsInBounds.Proofs.TammesTwo
