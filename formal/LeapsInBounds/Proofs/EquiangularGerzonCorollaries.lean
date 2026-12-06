module

public import LeapsInBounds.Proofs.EquiangularGerzon

/-!
# Gerzon's bound in dimensions 3, 7 and 23

In each dimension the absolute bound is attained. These corollaries certify
the upper bounds by specializing Gerzon's theorem for real equiangular lines.
-/

namespace LeapsInBounds.Proofs.EquiangularGerzonCorollaries

/-- At most six pairwise equiangular lines in real dimension three. -/
public theorem upper_three : EquiangularLines.UpperBound 3 6 :=
  EquiangularGerzon.absolute 3

/-- At most 28 pairwise equiangular lines in real dimension seven. -/
public theorem upper_seven : EquiangularLines.UpperBound 7 28 :=
  EquiangularGerzon.absolute 7

/-- At most 276 pairwise equiangular lines in real dimension 23. -/
public theorem upper_twenty_three : EquiangularLines.UpperBound 23 276 :=
  EquiangularGerzon.absolute 23

end LeapsInBounds.Proofs.EquiangularGerzonCorollaries
