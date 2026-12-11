module

public import LeapsInBounds.Proofs.DiskCoveringRationalFan
import Mathlib.Tactic

/-! # A rational covering of the unit disk with 18 disks

The 18-site configuration is from VonEquinox/DiskCoveringSolve,
revision `089584973f41e6374ce110f6e5b5ee456df19352`.
The primary bundle numbers twelve boundary vertices before the eighteen centers. In
`cover18/proof_bundle/core/root18.json`, entries 22 through 57
(zero-based) of `xnum/Qx` are rounded to 16 decimal places. The finite decimals are
used as rational centers. The cyclic lists encode the lines bounding
each clipped nearest-site cell. -/

namespace LeapsInBounds.Proofs.DiskCoveringEighteen

open DiskCoveringRationalFan

private def sites : Fin 18 → QPoint :=
  ![(324971340741/390625000000, -2365346643299759/10000000000000000),
    (7853487300783833/10000000000000000, 1952489095533517/10000000000000000),
    (6464356113115953/10000000000000000, 3177497012371039/5000000000000000),
    (2081301870847169/10000000000000000, 122398654130429/156250000000000),
    (-1235722238569127/5000000000000000, 4377122364082663/5000000000000000),
    (-6803246582310939/10000000000000000, 1185816208048763/2000000000000000),
    (-3561668936892943/5000000000000000, 2025318420487241/10000000000000000),
    (-4452473476983577/5000000000000000, -11703225643653/80000000000000),
    (-1676868273525877/2500000000000000, -38403004468271/62500000000000),
    (-2351341939061427/10000000000000000, -3878367827647559/5000000000000000),
    (2153940453470493/10000000000000000, -8805361408516429/10000000000000000),
    (5651492333313343/10000000000000000, -2896122876288691/5000000000000000),
    (-486069155302629/2500000000000000, 4112089329863891/10000000000000000),
    (1314704758252329/5000000000000000, 3093521830852751/10000000000000000),
    (41501224612421/125000000000000, -29499230616883/312500000000000),
    (152136839307697/2500000000000000, -1003535681897237/2500000000000000),
    (-954216102547177/2500000000000000, -2474072818411183/10000000000000000),
    (-1947756437392131/10000000000000000, 55378911700791/1000000000000000)]

private def sides : Fin 18 → List (Side 18) :=
  ![[.near 11, .cap 0, .near 1, .near 14],
    [.near 14, .near 0, .cap 1, .near 2, .near 13],
    [.near 13, .near 1, .cap 2, .near 3],
    [.near 12, .near 13, .near 2, .cap 3, .near 4],
    [.near 12, .near 3, .cap 4, .near 5],
    [.near 6, .near 12, .near 4, .cap 5],
    [.near 7, .near 16, .near 17, .near 12, .near 5, .cap 6],
    [.near 8, .near 16, .near 6, .cap 7],
    [.near 9, .near 16, .near 7, .cap 8],
    [.cap 9, .near 10, .near 15, .near 16, .near 8],
    [.cap 10, .near 11, .near 15, .near 9],
    [.near 10, .cap 11, .near 0, .near 14, .near 15],
    [.near 6, .near 17, .near 13, .near 3, .near 4, .near 5],
    [.near 17, .near 14, .near 1, .near 2, .near 3, .near 12],
    [.near 15, .near 11, .near 0, .near 1, .near 13, .near 17],
    [.near 9, .near 10, .near 11, .near 14, .near 17, .near 16],
    [.near 8, .near 9, .near 15, .near 17, .near 6, .near 7],
    [.near 16, .near 15, .near 14, .near 13, .near 12, .near 6]]

private def radius : ℚ := 14508385882029/50000000000000

private theorem cells (i : Fin 18) : checkCell sites radius i (sides i) = true := by
  fin_cases i <;> decide +kernel

/-- Rational upper radius for the published 18-site configuration. -/
public theorem upper : DiskCovering.RadicalUpperBound 18 [(14508385882029,1)] 50000000000000 := by
  have h := certified sites radius (by norm_num [radius]) sides cells
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using h

end LeapsInBounds.Proofs.DiskCoveringEighteen
