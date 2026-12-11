module

public import LeapsInBounds.Proofs.DiskCoveringRationalFan
import Mathlib.Tactic

/-! # A rational covering of the unit disk with 17 disks

The 17-site configuration is from VonEquinox/DiskCoveringSolve,
revision `089584973f41e6374ce110f6e5b5ee456df19352`.
The published system places twelve boundary vertices before the seventeen centers. In
`cover17/proof_bundle/core/root17.json`, entries 22 through 55
(zero-based) of `xnum/Qx` are rounded to 16 decimal places. The finite decimals are
used as rational centers. The cyclic lists encode the lines bounding
each clipped nearest-site cell. -/

namespace LeapsInBounds.Proofs.DiskCoveringSeventeen

open DiskCoveringRationalFan

private def sites : Fin 17 → QPoint :=
  ![(2035364518883969/2500000000000000, -467244385451813/2000000000000000),
    (296723776755077/400000000000000, 374656054648993/2500000000000000),
    (278066725412477/400000000000000, 116556033179351/200000000000000),
    (2449216337377671/10000000000000000, 266989204424359/312500000000000),
    (-482682320528547/2500000000000000, 7597169341553097/10000000000000000),
    (-1489584087461037/2500000000000000, 1546131648760157/2500000000000000),
    (-7598556637205073/10000000000000000, 545108580878799/2500000000000000),
    (-4165529342612447/5000000000000000, -521032775239341/2500000000000000),
    (-1416331017523679/2500000000000000, -5417453345055491/10000000000000000),
    (-2453683267669987/10000000000000000, -8542372739180013/10000000000000000),
    (56075258239023/200000000000000, -2156789795815521/2500000000000000),
    (549474762713071/1000000000000000, -5204012670053447/10000000000000000),
    (-8043764770949/2500000000000000, -4194249606710939/10000000000000000),
    (-3050679578762559/10000000000000000, -530341666553523/5000000000000000),
    (-2024077502733441/10000000000000000, 31461298865477/125000000000000),
    (2196703651420057/10000000000000000, 1786565004810887/5000000000000000),
    (1287930111646127/5000000000000000, -739152751187471/10000000000000000)]

private def sides : Fin 17 → List (Side 17) :=
  ![[.near 11, .cap 0, .near 1, .near 16],
    [.near 16, .near 0, .cap 1, .near 2, .near 15],
    [.near 1, .cap 2, .near 3, .near 15],
    [.near 15, .near 2, .cap 3, .near 4],
    [.near 14, .near 15, .near 3, .cap 4, .near 5],
    [.near 6, .near 14, .near 4, .cap 5],
    [.near 7, .near 13, .near 14, .near 5, .cap 6],
    [.near 8, .near 13, .near 6, .cap 7],
    [.near 9, .near 12, .near 13, .near 7, .cap 8],
    [.cap 9, .near 10, .near 12, .near 8],
    [.cap 10, .near 11, .near 12, .near 9],
    [.near 10, .cap 11, .near 0, .near 16, .near 12],
    [.near 9, .near 10, .near 11, .near 16, .near 13, .near 8],
    [.near 8, .near 12, .near 16, .near 14, .near 6, .near 7],
    [.near 13, .near 16, .near 15, .near 4, .near 5, .near 6],
    [.near 16, .near 1, .near 2, .near 3, .near 4, .near 14],
    [.near 12, .near 11, .near 0, .near 1, .near 15, .near 14, .near 13]]

private def radius : ℚ := 7463289731411/25000000000000

private theorem cells (i : Fin 17) : checkCell sites radius i (sides i) = true := by
  fin_cases i <;> decide +kernel

/-- Rational upper radius for the published 17-site configuration. -/
public theorem upper : DiskCovering.RadicalUpperBound 17 [(7463289731411,1)] 25000000000000 := by
  have h := certified sites radius (by norm_num [radius]) sides cells
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using h

end LeapsInBounds.Proofs.DiskCoveringSeventeen
