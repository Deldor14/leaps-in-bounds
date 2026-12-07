module

public import LeapsInBounds.Proofs.TammesOrthoplex

namespace LeapsInBounds.Proofs.TammesSix

/-- Among six points on the sphere, two make an angle of at most 90 degrees. -/
public theorem upper : Tammes.RadicalUpperBound 6 [(90, 1)] 1 := by
  simpa [Tammes.RadicalUpperBound, radical] using
    TammesOrthoplex.right_angle_of_five_le (n := 6) (by decide)

end LeapsInBounds.Proofs.TammesSix
