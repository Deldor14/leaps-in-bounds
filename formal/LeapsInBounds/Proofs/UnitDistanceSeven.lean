module

public import LeapsInBounds.Proofs.UnitDistanceSix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

namespace LeapsInBounds.Proofs.UnitDistanceSeven

open Finset SimpleGraph UnitDistance
open scoped BigOperators

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

open Classical in
private theorem erase_add_degree (s : Finset Plane) (v : s) :
    unitPairs (s.erase v.val) + (unitDistanceGraph (s : Set Plane)).degree v = unitPairs s := by
  let G := unitDistanceGraph (s : Set Plane)
  let H := unitDistanceGraph ((s.erase v.val : Finset Plane) : Set Plane)
  let iso : G.induce {v}ᶜ ≃g H := {
    toFun := fun x => ⟨x.val.val, mem_erase.mpr
      ⟨fun h => x.property (Subtype.ext h), x.val.property⟩⟩
    invFun := fun x => ⟨⟨x.val, (mem_erase.mp x.property).2⟩,
      fun h => (mem_erase.mp x.property).1 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  change H.edgeSet.ncard + G.degree v = G.edgeSet.ncard
  simp only [Set.ncard_eq_toFinset_card']
  change H.edgeFinset.card + G.degree v = G.edgeFinset.card
  rw [← iso.card_edgeFinset_eq, card_edgeFinset_induce_compl_singleton,
    card_edgeFinset_deleteIncidenceSet, Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)]

open Classical in
/-- Each unit pair survives deletion of every vertex except its two endpoints. -/
public theorem sum_unitPairs_erase (s : Finset (EuclideanSpace ℝ (Fin 2))) :
    (∑ v : s, unitPairs (s.erase v.val)) + 2 * unitPairs s = s.card * unitPairs s := by
  let G := unitDistanceGraph (s : Set Plane)
  have h := Finset.sum_congr (s₁ := (univ : Finset s)) rfl (fun v _ => erase_add_degree s v)
  rw [Finset.sum_add_distrib] at h
  change (∑ v : s, unitPairs (s.erase v.val)) + (∑ v : s, G.degree v) = ∑ _ : s, unitPairs s at h
  have degrees : (∑ v : s, G.degree v) = 2 * G.edgeFinset.card := by
    convert! G.sum_degrees_eq_twice_card_edges
  rw [degrees] at h
  simpa [unitPairs, Set.ncard_eq_toFinset_card', edgeFinset, G] using h

/-- At most twelve unordered pairs among seven planar points are at unit distance. -/
public theorem upper : UnitDistance.UpperBound 7 12 := by
  classical
  intro s hs
  have bound (v : s) : unitPairs (s.erase v.val) ≤ 9 :=
    UnitDistanceSix.upper _ (by rw [card_erase_of_mem v.property, hs])
  have h := Finset.sum_le_sum (s := (univ : Finset s)) (fun v _ => bound v)
  have hle : (∑ v : s, unitPairs (s.erase v.val)) ≤ 63 := by simpa [hs] using h
  have count := sum_unitPairs_erase s
  rw [hs] at count
  omega

end LeapsInBounds.Proofs.UnitDistanceSeven
