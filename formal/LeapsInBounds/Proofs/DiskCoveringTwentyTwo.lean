module

public import LeapsInBounds.Proofs.DiskCoveringRationalFan
import Mathlib.Tactic

/-! # A rational covering of the unit disk with 22 disks

Coordinates from Liyang1145/DiskCoveringProofs, file
`assets/configurations/coordinates.csv`, revision
`6869e8ad9a92693e88b891e74ec3e10f703b4146`. The finite decimals are
used as rational centers. The cyclic lists encode the lines bounding
each clipped nearest-site cell. -/

namespace LeapsInBounds.Proofs.DiskCoveringTwentyTwo

open DiskCoveringRationalFan

private def sites : Fin 22 → QPoint :=
  ![(403011202823/500000000000, -162815830917/1000000000000),
    (221107594339/250000000000, 28168012729/125000000000),
    (125968258489/200000000000, 528659682151/1000000000000),
    (75050441507/200000000000, 831975262469/1000000000000),
    (-5155790097/250000000000, 822043671867/1000000000000),
    (-41649852831/100000000000, 162422416253/200000000000),
    (-655557952813/1000000000000, 31025750627/62500000000),
    (-223654344329/250000000000, 451779847/2500000000),
    (-31873769433/40000000000, -50757005079/250000000000),
    (-349535547167/500000000000, -73345997429/125000000000),
    (-1690452783/5000000000, -14991676207/20000000000),
    (22889981133/1000000000000, -912399641267/1000000000000),
    (75050441507/200000000000, -731687702467/1000000000000),
    (45475902121/62500000000, -550975763667/1000000000000),
    (221107594339/500000000000, 28168012729/250000000000),
    (0, 0),
    (-349535547167/1000000000000, -73345997429/250000000000),
    (11444990567/1000000000000, -228099910317/500000000000),
    (45475902121/125000000000, -275487881833/1000000000000),
    (187626103767/1000000000000, 83197526247/200000000000),
    (-41649852831/200000000000, 50757005079/125000000000),
    (-223654344329/500000000000, 451779847/5000000000)]

private def sides : Fin 22 → List (Side 22) :=
  ![[.near 13, .cap 0, .near 1, .near 14, .near 18],
    [.near 0, .cap 1, .near 2, .near 14],
    [.near 14, .near 1, .cap 2, .near 3, .near 19],
    [.near 19, .near 2, .cap 3, .near 4],
    [.near 20, .near 19, .near 3, .cap 4, .near 5],
    [.near 20, .near 4, .cap 5, .near 6],
    [.near 7, .near 21, .near 20, .near 5, .cap 6],
    [.near 8, .near 21, .near 6, .cap 7],
    [.near 9, .near 16, .near 21, .near 7, .cap 8],
    [.near 10, .near 16, .near 8, .cap 9],
    [.cap 10, .near 11, .near 17, .near 16, .near 9],
    [.cap 11, .near 12, .near 17, .near 10],
    [.cap 12, .near 13, .near 18, .near 17, .near 11],
    [.near 12, .cap 13, .near 0, .near 18],
    [.near 18, .near 0, .near 1, .near 2, .near 19, .near 15],
    [.near 16, .near 17, .near 18, .near 14, .near 19, .near 20, .near 21],
    [.near 9, .near 10, .near 17, .near 15, .near 21, .near 8],
    [.near 10, .near 11, .near 12, .near 18, .near 15, .near 16],
    [.near 12, .near 13, .near 0, .near 14, .near 15, .near 17],
    [.near 15, .near 14, .near 2, .near 3, .near 4, .near 20],
    [.near 21, .near 15, .near 19, .near 4, .near 5, .near 6],
    [.near 8, .near 16, .near 15, .near 20, .near 6, .near 7]]

private def radius : ℚ := 197852703/781250000

private theorem cells (i : Fin 22) : checkCell sites radius i (sides i) = true := by
  fin_cases i <;> decide +kernel

/-- Rational upper radius for the published 22-site configuration. -/
public theorem upper : DiskCovering.RadicalUpperBound 22 [(197852703,1)] 781250000 := by
  have h := certified sites radius (by norm_num [radius]) sides cells
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using h

end LeapsInBounds.Proofs.DiskCoveringTwentyTwo
