module

public import LeapsInBounds.Statements.BinaryCode
import LeapsInBounds.Proofs.BinaryCodePuncturedPacking
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.BinaryCodeSixteenFour

/-- After puncturing a length-sixteen code, its disjoint radius-one
balls each occupy sixteen of the 32768 length-fifteen binary words. -/
public theorem upper : BinaryCode.UpperBound 16 4 2048 := by
  intro C hC
  have bound := BinaryCodePuncturedPacking.punctured_packing (n := 15) C hC
  omega

end LeapsInBounds.Proofs.BinaryCodeSixteenFour
