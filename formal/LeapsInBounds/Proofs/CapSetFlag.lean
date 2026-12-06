module

public import LeapsInBounds.Statements.CapSet
public import LeapsInBounds.Proofs.CapSetFlag.ExactDim5

/-!
# Codimension-2 Affine-Plane Flag Upper Bounds for Cap Sets (`n = 5, 6, 7, 8`)

Proves `r(5) <= 45` (Edel-Ferret-Landjev-Storme 2002) together with unconditional
1-step Farkas bounds `r(6) <= 114` (Bierbrauer-Edel 2002), `r(7) <= 296`, and `r(8) <= 783`
(Edel-Elsholtz-Geroldinger-Kubertin-Rackham 2007), and conditional propagation
`r(7) <= 286 -> r(8) <= 759 -> r(9) <= 2041 -> r(10) <= 5548`, inside the pure Lean 4
kernel (`0 sorry`, `0 native_decide`, standard axioms only).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CapSetFlag

set_option maxHeartbeats 10000000
set_option maxRecDepth 200000

theorem upper_5 : LeapsInBounds.CapSet.UpperBound 5 45 := upperBound_5
theorem upper_6 : LeapsInBounds.CapSet.UpperBound 6 114 := upperBound_6_1step
theorem upper_7 : LeapsInBounds.CapSet.UpperBound 7 296 := upperBound_7_uncond_1step
theorem upper_8 : LeapsInBounds.CapSet.UpperBound 8 783 := upperBound_8_uncond_1step

theorem upper_8_of_286 (hu7 : LeapsInBounds.CapSet.UpperBound 7 286) :
    LeapsInBounds.CapSet.UpperBound 8 759 :=
  hyperplane_farkas_clamped (n := 7) (R := 286) (M := 760) (by decide) hu7 28521 97 5491262408 rfl (by decide)

theorem upper_9_of_286 (hu7 : LeapsInBounds.CapSet.UpperBound 7 286) :
    LeapsInBounds.CapSet.UpperBound 9 2041 :=
  hyperplane_farkas_clamped (n := 8) (R := 759) (M := 2042) (by decide) (upper_8_of_286 hu7) 166383 236 231259391654 rfl (by decide)

theorem upper_10_of_286 (hu7 : LeapsInBounds.CapSet.UpperBound 7 286) :
    LeapsInBounds.CapSet.UpperBound 10 5548 :=
  hyperplane_farkas_clamped (n := 9) (R := 2041) (M := 5549) (by decide) (upper_9_of_286 hu7) 990153 575 10162733350403 rfl (by decide)

end LeapsInBounds.Proofs.CapSetFlag
