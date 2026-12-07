module

public import LeapsInBounds.Proofs.HeilbronnSquareArea

namespace LeapsInBounds.Proofs.HeilbronnSquareFour

/-- Among four points in the unit square the smallest triangle has area at most one half. -/
public theorem upper : Heilbronn.SquareRadicalUpperBound 4 [(1, 1)] 2 := by
  simpa [Heilbronn.SquareRadicalUpperBound, radical] using
    HeilbronnSquareArea.square_upper (n := 4) (by decide)

end LeapsInBounds.Proofs.HeilbronnSquareFour
