module

public import LeapsInBounds.Proofs.BinaryCode.FastEval

/-! A rational dual certificate for the binary code bound of 17,804
listed by Agrell, Vardy and Zeger (2001). It uses the registry's
Delsarte and constant-weight Johnson verifier. -/

namespace LeapsInBounds.Proofs.BinaryCodeDelsarteLong

open BinaryCode

/-- The nonzero shell multiplier is at distance 24. With constant
coefficient 1995 the dual objective is 35520512 / 1995. -/
public theorem upper_27_8 : UpperBound 27 8 17804 :=
  @upperBound_of_fastDelsarteCWCert 26 4 17804
    [1995, 1176, 680, 350, 175, 70, 26, 5, 0, 0, 0, 1]
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 327680]
    0 (by decide)

end LeapsInBounds.Proofs.BinaryCodeDelsarteLong
