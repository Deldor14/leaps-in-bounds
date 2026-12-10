module

public import LeapsInBounds.Proofs.DiskCoveringRationalFan
import Mathlib.Tactic

/-! # A rational covering of the unit disk with 11 disks

Coordinates from Liyang1145/DiskCoveringProofs, file
`assets/configurations/coordinates.csv`, revision
`6869e8ad9a92693e88b891e74ec3e10f703b4146`. The finite decimals are
used as rational centers. The cyclic lists encode the lines bounding
each clipped nearest-site cell. -/

namespace LeapsInBounds.Proofs.DiskCoveringEleven

open DiskCoveringRationalFan

private def sites : Fin 11 → QPoint :=
  ![(-764706176023/1000000000000, -74592453133/250000000000),
    (-177893696487/500000000000, -673611117709/1000000000000),
    (9483655437/100000000000, -86803015193/125000000000),
    (61581166879/100000000000, -299304283093/500000000000),
    (892521729913/1000000000000, 0),
    (61581166879/100000000000, 299304283093/500000000000),
    (9483655437/100000000000, 86803015193/125000000000),
    (-177893696487/500000000000, 673611117709/1000000000000),
    (-764706176023/1000000000000, 74592453133/250000000000),
    (136488733173/500000000000, 0),
    (-149428498927/1000000000000, 0)]

private def sides : Fin 11 → List (Side 11) :=
  ![[.near 1, .near 10, .near 8, .cap 0],
    [.cap 1, .near 2, .near 10, .near 0],
    [.cap 2, .near 3, .near 9, .near 10, .near 1],
    [.cap 3, .near 4, .near 9, .near 2],
    [.near 3, .cap 4, .near 5, .near 9],
    [.near 9, .near 4, .cap 5, .near 6],
    [.near 10, .near 9, .near 5, .cap 6, .near 7],
    [.near 10, .near 6, .cap 7, .near 8],
    [.near 0, .near 10, .near 7, .cap 8],
    [.near 2, .near 3, .near 4, .near 5, .near 6, .near 10],
    [.near 1, .near 2, .near 9, .near 6, .near 7, .near 8, .near 0]]

private def radius : ℚ := 189991927/500000000

private theorem cells (i : Fin 11) : checkCell sites radius i (sides i) = true := by
  fin_cases i <;> decide +kernel

/-- Rational upper radius for the published 11-site configuration. -/
public theorem upper : DiskCovering.RadicalUpperBound 11 [(189991927,1)] 500000000 := by
  have h := certified sites radius (by norm_num [radius]) sides cells
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using h

end LeapsInBounds.Proofs.DiskCoveringEleven
