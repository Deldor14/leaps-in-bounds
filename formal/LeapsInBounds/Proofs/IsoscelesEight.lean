module

public import LeapsInBounds.Proofs.IsoscelesBlokhuis

namespace LeapsInBounds.Proofs.IsoscelesEight

/-- Blokhuis's upper bound in dimension eight matches Lisoněk's 45-point construction. -/
public theorem upper_eight : IsoscelesSet.UpperBound 8 45 := IsoscelesBlokhuis.upper 8

end LeapsInBounds.Proofs.IsoscelesEight
