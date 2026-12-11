module

public import LeapsInBounds.Proofs.DiskCoveringRationalFan
import Mathlib.Tactic

/-! # A rational covering of the unit disk with 12 disks

Coordinates from Liyang1145/DiskCoveringProofs, file
`assets/configurations/coordinates.csv`, revision
`6869e8ad9a92693e88b891e74ec3e10f703b4146`. The finite decimals are
used as rational centers. The cyclic lists encode the lines bounding
each clipped nearest-site cell. -/

namespace LeapsInBounds.Proofs.DiskCoveringTwelve

open DiskCoveringRationalFan

private def sites : Fin 12 → QPoint :=
  ![(819672312309/1000000000000, 312853440891/1000000000000),
    (192292254791/500000000000, 666119910399/1000000000000),
    (-69448564341/500000000000, 216570941421/250000000000),
    (-170193795907/250000000000, 553430324793/1000000000000),
    (-769169019163/1000000000000, 0),
    (-170193795907/250000000000, -553430324793/1000000000000),
    (-69448564341/500000000000, -216570941421/250000000000),
    (192292254791/500000000000, -666119910399/1000000000000),
    (819672312309/1000000000000, -312853440891/1000000000000),
    (139120830437/500000000000, 0),
    (-139120830437/1000000000000, 60241086677/250000000000),
    (-139120830437/1000000000000, -60241086677/250000000000)]

private def sides : Fin 12 → List (Side 12) :=
  ![[.near 8, .cap 0, .near 1, .near 9],
    [.near 10, .near 9, .near 0, .cap 1, .near 2],
    [.near 10, .near 1, .cap 2, .near 3],
    [.near 4, .near 10, .near 2, .cap 3],
    [.near 5, .near 11, .near 10, .near 3, .cap 4],
    [.near 6, .near 11, .near 4, .cap 5],
    [.cap 6, .near 7, .near 11, .near 5],
    [.cap 7, .near 8, .near 9, .near 11, .near 6],
    [.near 7, .cap 8, .near 0, .near 9],
    [.near 7, .near 8, .near 0, .near 1, .near 10, .near 11],
    [.near 4, .near 11, .near 9, .near 1, .near 2, .near 3],
    [.near 6, .near 7, .near 9, .near 10, .near 4, .near 5]]

private def radius : ℚ := 90275741/250000000

private theorem cells (i : Fin 12) : checkCell sites radius i (sides i) = true := by
  fin_cases i <;> decide +kernel

/-- Rational upper radius for the published 12-site configuration. -/
public theorem upper : DiskCovering.RadicalUpperBound 12 [(90275741,1)] 250000000 := by
  have h := certified sites radius (by norm_num [radius]) sides cells
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using h

end LeapsInBounds.Proofs.DiskCoveringTwelve
