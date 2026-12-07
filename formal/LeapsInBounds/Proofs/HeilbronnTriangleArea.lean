module

public import LeapsInBounds.Proofs.HeilbronnHull

/-! The three-point case of the Heilbronn problem in a triangle, in the
normalization by the area of the containing triangle. The finite hull check
is the one already proved in this project by yuiseki. -/

namespace LeapsInBounds.Proofs.HeilbronnTriangleArea

/-- The area of the triangle formed by three points is at most that of its container. -/
public theorem upper : Heilbronn.TriangleRadicalUpperBound 3 [(1, 1)] 1 :=
  HeilbronnHull.triangle_upper_of_check (p := 1) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.HeilbronnTriangleArea
