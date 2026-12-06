module

public import LeapsInBounds.Proofs.DiskCoveringRotatedPolygon

namespace LeapsInBounds.Proofs.DiskCoveringFour

/-- Four equal disks covering the unit disk have radius at least √2/2. -/
public theorem lower_four : DiskCovering.RadicalLowerBound 4 [(1, 2)] 2 := by
  simpa [DiskCovering.RadicalLowerBound, radical, Real.sin_pi_div_four] using
    DiskCoveringRotatedPolygon.polygon_lower (n := 4) (by decide)

end LeapsInBounds.Proofs.DiskCoveringFour
