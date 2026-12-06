module

public import LeapsInBounds.Statements.IsoscelesSet
public import LeapsInBounds.Proofs.IsoscelesPlane.Yoo

namespace LeapsInBounds.Proofs.IsoscelesPlane

/-- Kelly's planar upper bound, formalized by Eonwoo Yoo. -/
public theorem upper_two : IsoscelesSet.UpperBound 2 6 := of_set_bound OMA.E503R2.ncard_le_six

end LeapsInBounds.Proofs.IsoscelesPlane
