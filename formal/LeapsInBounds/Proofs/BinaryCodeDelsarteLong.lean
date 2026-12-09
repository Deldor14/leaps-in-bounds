module

public import LeapsInBounds.Proofs.BinaryCode.FastEval

/-! Rational dual certificates for binary code upper bounds tabulated by
Agrell, Vardy and Zeger and by Mounits, Etzion and Litsyn. Each proof
applies the registry's Delsarte and constant-weight Johnson verifier. -/

namespace LeapsInBounds.Proofs.BinaryCodeDelsarteLong

open BinaryCode

/-- The nonzero shell multiplier is at distance 24. With constant
coefficient 1995 the dual objective is 35520512 / 1995. -/
public theorem upper_27_8 : UpperBound 27 8 17804 :=
  @upperBound_of_fastDelsarteCWCert 26 4 17804
    [1995, 1176, 680, 350, 175, 70, 26, 5, 0, 0, 0, 1]
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 327680]
    0 (by decide)

/-- The dual objective is 2359296/49. -/
public theorem upper_25_6 : UpperBound 25 6 48148 :=
  @upperBound_of_fastDelsarteCWCert 24 3 48148
    [4900, 3710, 2324, 1644, 915, 575, 260, 124, 34, 0, 0, 0, 9]
    []
    0 (by decide)

/-- The dual objective is 589824/7. -/
public theorem upper_26_6 : UpperBound 26 6 84260 :=
  @upperBound_of_fastDelsarteCWCert 25 3 84260
    [6860, 5040, 3430, 2268, 1470, 810, 490, 180, 98, 0, 0, 0, 0, 9]
    []
    17694720 (by decide)

end LeapsInBounds.Proofs.BinaryCodeDelsarteLong
