module

public import LeapsInBounds.Proofs.IsoscelesTransfer
import LeapsInBounds.Proofs.IsoscelesBlokhuis.Yoo

namespace LeapsInBounds.Proofs.IsoscelesBlokhuis

/-- Blokhuis's upper bound in any dimension, from Eonwoo Yoo's Lean proof. -/
public theorem upper (d : ℕ) : IsoscelesSet.UpperBound d ((d+2).choose 2) :=
  IsoscelesPlane.of_set_bound fun h => (erdos_503_finite_and_card_le d _ h).2

/-- The upper bound in dimension six is attained by a known 28-point construction. -/
public theorem upper_six : IsoscelesSet.UpperBound 6 28 := upper 6

end LeapsInBounds.Proofs.IsoscelesBlokhuis
