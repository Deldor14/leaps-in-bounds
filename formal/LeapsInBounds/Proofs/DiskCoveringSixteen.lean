module

public import LeapsInBounds.Proofs.DiskCoveringRationalFan
import Mathlib.Tactic

/-! # A rational covering of the unit disk with 16 disks

The 16-site configuration is from VonEquinox/DiskCoveringSolve,
revision `089584973f41e6374ce110f6e5b5ee456df19352`.
The primary system numbers the twelve boundary vertices before the sixteen centers. In
`cover16/proof_bundle/core/root16.json`, entries 22 through 53
(zero-based) of `xnum/Qx` are rounded to 16 decimal places. The finite decimals are
used as rational centers. The cyclic lists encode the lines bounding
each clipped nearest-site cell. -/

namespace LeapsInBounds.Proofs.DiskCoveringSixteen

open DiskCoveringRationalFan

private def sites : Fin 16 → QPoint :=
  ![(8281375901886497/10000000000000000, -2558569099638677/10000000000000000),
    (8281375901886497/10000000000000000, 2558569099638677/10000000000000000),
    (2596899788311031/5000000000000000, 5301582785113743/10000000000000000),
    (1201273916426311/5000000000000000, 8069272536296877/10000000000000000),
    (-1201273916426311/5000000000000000, 8069272536296877/10000000000000000),
    (-2596899788311031/5000000000000000, 5301582785113743/10000000000000000),
    (-8281375901886497/10000000000000000, 2558569099638677/10000000000000000),
    (-8281375901886497/10000000000000000, -2558569099638677/10000000000000000),
    (-2596899788311031/5000000000000000, -5301582785113743/10000000000000000),
    (-1201273916426311/5000000000000000, -8069272536296877/10000000000000000),
    (1201273916426311/5000000000000000, -8069272536296877/10000000000000000),
    (2596899788311031/5000000000000000, -5301582785113743/10000000000000000),
    (27191826443647/78125000000000, 0),
    (0, 382043381700947/1250000000000000),
    (-27191826443647/78125000000000, 0),
    (0, -382043381700947/1250000000000000)]

private def sides : Fin 16 → List (Side 16) :=
  ![[.near 11, .cap 0, .near 1, .near 12],
    [.near 0, .cap 1, .near 2, .near 12],
    [.near 12, .near 1, .cap 2, .near 3, .near 13],
    [.near 13, .near 2, .cap 3, .near 4],
    [.near 13, .near 3, .cap 4, .near 5],
    [.near 14, .near 13, .near 4, .cap 5, .near 6],
    [.near 7, .near 14, .near 5, .cap 6],
    [.near 8, .near 14, .near 6, .cap 7],
    [.cap 8, .near 9, .near 15, .near 14, .near 7],
    [.cap 9, .near 10, .near 15, .near 8],
    [.cap 10, .near 11, .near 15, .near 9],
    [.near 10, .cap 11, .near 0, .near 12, .near 15],
    [.near 11, .near 0, .near 1, .near 2, .near 13, .near 15],
    [.near 14, .near 15, .near 12, .near 2, .near 3, .near 4, .near 5],
    [.near 8, .near 15, .near 13, .near 5, .near 6, .near 7],
    [.near 9, .near 10, .near 11, .near 12, .near 13, .near 14, .near 8]]

private def radius : ℚ := 30821980189863/100000000000000

private theorem cells (i : Fin 16) : checkCell sites radius i (sides i) = true := by
  fin_cases i <;> decide +kernel

/-- Rational upper radius for the published 16-site configuration. -/
public theorem upper : DiskCovering.RadicalUpperBound 16 [(30821980189863,1)] 100000000000000 := by
  have h := certified sites radius (by norm_num [radius]) sides cells
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using h

end LeapsInBounds.Proofs.DiskCoveringSixteen
