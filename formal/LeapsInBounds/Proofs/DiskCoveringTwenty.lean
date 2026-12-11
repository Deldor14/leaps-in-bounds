module

public import LeapsInBounds.Proofs.DiskCoveringRationalFan
import Mathlib.Tactic

/-! # A rational covering of the unit disk with 20 disks

The 20-site configuration is from VonEquinox/DiskCoveringSolve,
revision `089584973f41e6374ce110f6e5b5ee456df19352`.
The published system places thirteen boundary vertices before the twenty centers. In
`cover20/proof_bundle/core/root20.json`, entries 24 through 63
(zero-based) of `xnum/Qx` are rounded to 16 decimal places. The finite decimals are
used as rational centers. The cyclic lists encode the lines bounding
each clipped nearest-site cell. -/

namespace LeapsInBounds.Proofs.DiskCoveringTwenty

open DiskCoveringRationalFan

private def sites : Fin 20 → QPoint :=
  ![(7617842894801921/10000000000000000, -1288875906586701/10000000000000000),
    (8597634862054801/10000000000000000, 1158581632460713/5000000000000000),
    (3134392025304403/5000000000000000, 3161918616297471/5000000000000000),
    (662616023085281/2500000000000000, 7257256476635929/10000000000000000),
    (-212761157933743/2500000000000000, 4679474816041761/5000000000000000),
    (-1132389594262969/2500000000000000, 3408125482460491/5000000000000000),
    (-526272766582607/625000000000000, 2232657751346529/5000000000000000),
    (-8311389636759451/10000000000000000, -161521704539399/10000000000000000),
    (-165104124587547/200000000000000, -4798280040015983/10000000000000000),
    (-2127008767664267/5000000000000000, -3571016023633437/5000000000000000),
    (-28757822517979/1000000000000000, -9526745281768599/10000000000000000),
    (368093751427417/1000000000000000, -91368822742563/125000000000000),
    (7711008550466241/10000000000000000, -1342911071043931/2500000000000000),
    (-114040206443583/10000000000000000, -66285060740247/10000000000000000),
    (-21711695382027/1250000000000000, -2396396702238159/5000000000000000),
    (3886656761197333/10000000000000000, -2509268941973633/10000000000000000),
    (1939558673816241/5000000000000000, 563677357804439/2500000000000000),
    (-128346034699383/5000000000000000, 577395020003937/1250000000000000),
    (-2125273793049001/5000000000000000, 2221234631945781/10000000000000000),
    (-2087544246660151/5000000000000000, -606685139842661/2500000000000000)]

private def sides : Fin 20 → List (Side 20) :=
  ![[.near 12, .cap 0, .near 1, .near 16, .near 15],
    [.near 0, .cap 1, .near 2, .near 16],
    [.near 16, .near 1, .cap 2, .near 3],
    [.near 16, .near 2, .cap 3, .near 4, .near 17],
    [.near 17, .near 3, .cap 4, .near 5],
    [.near 18, .near 17, .near 4, .cap 5, .near 6],
    [.near 7, .near 18, .near 5, .cap 6],
    [.near 8, .near 19, .near 18, .near 6, .cap 7],
    [.near 9, .near 19, .near 7, .cap 8],
    [.cap 9, .near 10, .near 14, .near 19, .near 8],
    [.cap 10, .near 11, .near 14, .near 9],
    [.near 10, .cap 11, .near 12, .near 15, .near 14],
    [.near 11, .cap 12, .near 0, .near 15],
    [.near 14, .near 15, .near 16, .near 17, .near 18, .near 19],
    [.near 9, .near 10, .near 11, .near 15, .near 13, .near 19],
    [.near 11, .near 12, .near 0, .near 16, .near 13, .near 14],
    [.near 15, .near 0, .near 1, .near 2, .near 3, .near 17, .near 13],
    [.near 13, .near 16, .near 3, .near 4, .near 5, .near 18],
    [.near 7, .near 19, .near 13, .near 17, .near 5, .near 6],
    [.near 8, .near 9, .near 14, .near 13, .near 18, .near 7]]

private def radius : ℚ := 27084817843999/100000000000000

private theorem cells (i : Fin 20) : checkCell sites radius i (sides i) = true := by
  fin_cases i <;> decide +kernel

/-- Rational upper radius for the published 20-site configuration. -/
public theorem upper : DiskCovering.RadicalUpperBound 20 [(27084817843999,1)] 100000000000000 := by
  have h := certified sites radius (by norm_num [radius]) sides cells
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using h

end LeapsInBounds.Proofs.DiskCoveringTwenty
