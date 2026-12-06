module

public import LeapsInBounds.Proofs.DegreeDiameterModFive

namespace LeapsInBounds.Proofs.DegreeDiameterFourTwo

/-- Elspas' degree-four, diameter-two upper bound. -/
public theorem upper : DegreeDiameter.UpperBound 4 2 15 :=
  DegreeDiameterModFive.upper 4 (by decide)

end LeapsInBounds.Proofs.DegreeDiameterFourTwo
