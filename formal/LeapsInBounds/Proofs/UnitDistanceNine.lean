module

public import LeapsInBounds.Proofs.UnitDistanceEight
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LeapsInBounds.Proofs.UnitDistanceNine

open Finset UnitDistance

/-- Each unit pair survives seven of the nine deletions. The eight-point bound
therefore gives at most eighteen unit pairs among nine planar points. -/
public theorem upper : UnitDistance.UpperBound 9 18 := by
  classical
  intro s hs
  have bound (v : s) : unitPairs (s.erase v.val) ≤ 14 :=
    UnitDistanceEight.upper _ (by rw [card_erase_of_mem v.property, hs])
  have h := Finset.sum_le_sum (s := (univ : Finset s)) (fun v _ => bound v)
  have total : (∑ v : s, unitPairs (s.erase v.val)) ≤ 126 := by simpa [hs] using h
  have count := UnitDistanceSeven.sum_unitPairs_erase s
  rw [hs] at count
  omega

end LeapsInBounds.Proofs.UnitDistanceNine
