module

public import LeapsInBounds.Proofs.DiskCoveringRationalFan
import Mathlib.Tactic

/-! # A rational covering of the unit disk with 15 disks

The 15-site configuration is from VonEquinox/DiskCoveringSolve,
revision `089584973f41e6374ce110f6e5b5ee456df19352`.
In the primary bundle, `core/system15.py` numbers the 11 boundary
vertices first. Entries 20 through 49 (zero-based) of `xnum/Qx` in
`cover15/proof_bundle/core/root15.json` are the center coordinates,
rounded here to 16 decimal places. The finite decimals are
used as rational centers. The cyclic lists encode the lines bounding
each clipped nearest-site cell. -/

namespace LeapsInBounds.Proofs.DiskCoveringFifteen

open DiskCoveringRationalFan

private def sites : Fin 15 → QPoint :=
  ![(7501349450026369/10000000000000000, -984662108884139/5000000000000000),
    (2179987940317809/2500000000000000, 582510736453829/2000000000000000),
    (4812078808987931/10000000000000000, 1520534013558001/2500000000000000),
    (176384890466313/2000000000000000, 8580450338885743/10000000000000000),
    (-4561323997956193/10000000000000000, 1563126502845073/2000000000000000),
    (-6479383108365023/10000000000000000, 1798582157443573/5000000000000000),
    (-8536739983999681/10000000000000000, -65601499599507/5000000000000000),
    (-1380399282276689/2000000000000000, -251274696889021/500000000000000),
    (-94280109259721/312500000000000, -42306511686289/62500000000000),
    (16426110814951/156250000000000, -4494013164826709/5000000000000000),
    (732690440499849/1250000000000000, -6328069273902869/10000000000000000),
    (121627827332829/400000000000000, 1015623669897983/10000000000000000),
    (-407310829376653/5000000000000000, 706494084368211/2000000000000000),
    (-367034500169049/1250000000000000, -980746420855277/10000000000000000),
    (735911077571989/5000000000000000, -414119836062719/1250000000000000)]

private def sides : Fin 15 → List (Side 15) :=
  ![[.near 14, .near 10, .cap 0, .near 1, .near 11],
    [.near 0, .cap 1, .near 2, .near 11],
    [.near 12, .near 11, .near 1, .cap 2, .near 3],
    [.near 12, .near 2, .cap 3, .near 4],
    [.near 5, .near 12, .near 3, .cap 4],
    [.near 6, .near 13, .near 12, .near 4, .cap 5],
    [.near 7, .near 13, .near 5, .cap 6],
    [.near 8, .near 13, .near 6, .cap 7],
    [.cap 8, .near 9, .near 14, .near 13, .near 7],
    [.cap 9, .near 10, .near 14, .near 8],
    [.near 9, .cap 10, .near 0, .near 14],
    [.near 13, .near 14, .near 0, .near 1, .near 2, .near 12],
    [.near 13, .near 11, .near 2, .near 3, .near 4, .near 5],
    [.near 7, .near 8, .near 14, .near 11, .near 12, .near 5, .near 6],
    [.near 8, .near 9, .near 10, .near 0, .near 11, .near 13]]

private def radius : ℚ := 31814293085927/100000000000000

private theorem cells (i : Fin 15) : checkCell sites radius i (sides i) = true := by
  fin_cases i <;> decide +kernel

/-- Rational upper radius for the published 15-site configuration. -/
public theorem upper : DiskCovering.RadicalUpperBound 15 [(31814293085927,1)] 100000000000000 := by
  have h := certified sites radius (by norm_num [radius]) sides cells
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using h

end LeapsInBounds.Proofs.DiskCoveringFifteen
