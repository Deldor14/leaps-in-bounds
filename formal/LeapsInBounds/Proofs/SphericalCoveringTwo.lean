module

public import LeapsInBounds.Proofs.SphericalCoveringHemisphere

namespace LeapsInBounds.Proofs.SphericalCoveringTwo

/-- Two equal caps also need a radius of at least a right angle to cover the sphere. -/
public theorem lower : SphericalCovering.RadicalLowerBound 2 [(90, 1)] 1 := by
  simpa [SphericalCovering.RadicalLowerBound, radical] using
    SphericalCoveringHemisphere.lower_of_lt_three (n := 1) (by decide)

end LeapsInBounds.Proofs.SphericalCoveringTwo
