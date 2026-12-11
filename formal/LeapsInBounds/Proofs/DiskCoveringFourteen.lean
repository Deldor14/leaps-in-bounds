module

public import LeapsInBounds.Proofs.DiskCoveringRationalFan
import Mathlib.Tactic

/-! # A rational covering of the unit disk with 14 disks

Coordinates from Liyang1145/DiskCoveringProofs, file
`assets/configurations/coordinates.csv`, revision
`6869e8ad9a92693e88b891e74ec3e10f703b4146`. The finite decimals are
used as rational centers. The cyclic lists encode the lines bounding
each clipped nearest-site cell. -/

namespace LeapsInBounds.Proofs.DiskCoveringFourteen

open DiskCoveringRationalFan

private def sites : Fin 14 → QPoint :=
  ![(-158773965791/250000000000, -454251192613/1000000000000),
    (-158773965791/250000000000, 454251192613/1000000000000),
    (158773965791/250000000000, -454251192613/1000000000000),
    (158773965791/250000000000, 454251192613/1000000000000),
    (-58388223793/200000000000, -421233691177/500000000000),
    (-58388223793/200000000000, 421233691177/500000000000),
    (58388223793/200000000000, -421233691177/500000000000),
    (58388223793/200000000000, 421233691177/500000000000),
    (471686828689/500000000000, 0),
    (-471686828689/500000000000, 0),
    (6536361379/20000000000, 0),
    (-6536361379/20000000000, 0),
    (0, 194309348399/500000000000),
    (0, -194309348399/500000000000)]

private def sides : Fin 14 → List (Side 14) :=
  ![[.near 4, .near 13, .near 11, .near 9, .cap 0],
    [.near 9, .near 11, .near 12, .near 5, .cap 1],
    [.near 6, .cap 2, .near 8, .near 10, .near 13],
    [.near 10, .near 8, .cap 3, .near 7, .near 12],
    [.cap 4, .near 6, .near 13, .near 0],
    [.near 12, .near 7, .cap 5, .near 1],
    [.cap 6, .near 2, .near 13, .near 4],
    [.near 12, .near 3, .cap 7, .near 5],
    [.near 2, .cap 8, .near 3, .near 10],
    [.near 0, .near 11, .near 1, .cap 9],
    [.near 13, .near 2, .near 8, .near 3, .near 12, .near 11],
    [.near 0, .near 13, .near 10, .near 12, .near 1, .near 9],
    [.near 11, .near 10, .near 3, .near 7, .near 5, .near 1],
    [.near 4, .near 6, .near 2, .near 10, .near 11, .near 0]]

private def radius : ℚ := 66346407/200000000

private theorem cells (i : Fin 14) : checkCell sites radius i (sides i) = true := by
  fin_cases i <;> decide +kernel

/-- Rational upper radius for the published 14-site configuration. -/
public theorem upper : DiskCovering.RadicalUpperBound 14 [(66346407,1)] 200000000 := by
  have h := certified sites radius (by norm_num [radius]) sides cells
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using h

end LeapsInBounds.Proofs.DiskCoveringFourteen
