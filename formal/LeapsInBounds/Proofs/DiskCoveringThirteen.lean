module

public import LeapsInBounds.Proofs.DiskCoveringRationalFan
import Mathlib.Tactic

/-! # A rational covering of the unit disk with 13 disks

Coordinates from the 13-disk configuration in Zhang and Zhou's
DiskCoveringSolve, revision `089584973f41e6374ce110f6e5b5ee456df19352`.
In the variable order of Section 2.1 of the accompanying proof,
entries 18 through 43 (zero-based) of `xnum/Qx` in
`cover13/proof_bundle/core/cover13_krawczyk_cert.json` are the center
coordinates. They are rounded to 15 decimal places here. The finite decimals are
used as rational centers. The cyclic lists encode the lines bounding
each clipped nearest-site cell. -/

namespace LeapsInBounds.Proofs.DiskCoveringThirteen

open DiskCoveringRationalFan

private def sites : Fin 13 → QPoint :=
  ![(92673424697631/125000000000000, -230830229126291/1000000000000000),
    (411671612918383/500000000000000, 149127007070013/500000000000000),
    (55059336934327/125000000000000, 75399478348023/100000000000000),
    (-34698722166581/1000000000000000, 142389711507807/200000000000000),
    (-460523278988367/1000000000000000, 167040177260877/250000000000000),
    (-813137159102941/1000000000000000, 15823090377517/62500000000000),
    (-758423147300241/1000000000000000, -288642951133261/1000000000000000),
    (-432717212335111/1000000000000000, -283209535525747/500000000000000),
    (-6539582841187/100000000000000, -43538760791253/50000000000000),
    (508513268554909/1000000000000000, -356463104747719/500000000000000),
    (48461727485153/200000000000000, 43843764978197/250000000000000),
    (-232539267581477/1000000000000000, 72400869763671/1000000000000000),
    (19985441664273/200000000000000, -281929850224561/1000000000000000)]

private def sides : Fin 13 → List (Side 13) :=
  ![[.near 9, .cap 0, .near 1, .near 10, .near 12],
    [.near 0, .cap 1, .near 2, .near 10],
    [.near 10, .near 1, .cap 2, .near 3],
    [.near 11, .near 10, .near 2, .cap 3, .near 4],
    [.near 11, .near 3, .cap 4, .near 5],
    [.near 6, .near 11, .near 4, .cap 5],
    [.near 7, .near 11, .near 5, .cap 6],
    [.cap 7, .near 8, .near 12, .near 11, .near 6],
    [.cap 8, .near 9, .near 12, .near 7],
    [.cap 9, .near 0, .near 12, .near 8],
    [.near 12, .near 0, .near 1, .near 2, .near 3, .near 11],
    [.near 6, .near 7, .near 12, .near 10, .near 3, .near 4, .near 5],
    [.near 8, .near 9, .near 0, .near 10, .near 11, .near 7]]

private def radius : ℚ := 10832670529/31250000000

private theorem cells (i : Fin 13) : checkCell sites radius i (sides i) = true := by
  fin_cases i <;> decide +kernel

/-- Rational upper radius for the published 13-site configuration. -/
public theorem upper : DiskCovering.RadicalUpperBound 13 [(10832670529,1)] 31250000000 := by
  have h := certified sites radius (by norm_num [radius]) sides cells
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using h

end LeapsInBounds.Proofs.DiskCoveringThirteen
