module

public import LeapsInBounds.Proofs.IsoscelesTransfer
import LeapsInBounds.Proofs.IsoscelesSpace.Yoo

namespace LeapsInBounds.Proofs.IsoscelesSpace

/-- Croft's eight-point spatial upper bound, formalized by Eonwoo Yoo. -/
public theorem upper_three : IsoscelesSet.UpperBound 3 8 :=
  IsoscelesPlane.of_set_bound OMA.E503R3.ncard_le_eight

end LeapsInBounds.Proofs.IsoscelesSpace
