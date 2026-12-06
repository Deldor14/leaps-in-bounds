module

public import LeapsInBounds.Statements.UnitDistance
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four points in the unit-distance graph

Three planar vectors have singular Gram matrix. If four points were pairwise
at unit distance, subtracting the first point from the other three would give
a Gram matrix with diagonal 1 and off-diagonal 1/2, of determinant 1/2.
This proves the upper bound in the four-point case recorded by Schade (1993).
-/

namespace LeapsInBounds.Proofs.UnitDistanceFour

open UnitDistance SimpleGraph Finset

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem dist_sq (u v : Plane) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private def dot (x y z w : ℝ) : ℝ := x * z + y * w

private theorem gram_det (x y z w r t : ℝ) :
    dot x y x y * (dot z w z w * dot r t r t - dot z w r t ^ 2) -
    dot x y z w * (dot x y z w * dot r t r t - dot x y r t * dot z w r t) +
    dot x y r t * (dot x y z w * dot z w r t - dot x y r t * dot z w z w) = 0 := by
  unfold dot
  ring

private theorem impossible (a b c d : Plane)
    (hab : dist a b = 1) (hac : dist a c = 1) (had : dist a d = 1)
    (hbc : dist b c = 1) (hbd : dist b d = 1) (hcd : dist c d = 1) : False := by
  let x (u : Plane) := u 0 - a 0
  let y (u : Plane) := u 1 - a 1
  have norm (u : Plane) (hu : dist a u = 1) : dot (x u) (y u) (x u) (y u) = 1 := by
    have := dist_sq a u
    rw [hu] at this
    dsimp [dot, x, y]
    nlinarith only [this]
  have cross (u v : Plane) (hu : dist a u = 1) (hv : dist a v = 1) (huv : dist u v = 1) :
      dot (x u) (y u) (x v) (y v) = 1 / 2 := by
    have h := dist_sq u v
    rw [huv] at h
    have h₁ := norm u hu
    have h₂ := norm v hv
    dsimp [dot, x, y] at *
    nlinarith only [h, h₁, h₂]
  have det := gram_det (x b) (y b) (x c) (y c) (x d) (y d)
  rw [norm b hab, norm c hac, norm d had, cross b c hab hac hbc, cross b d hab had hbd,
    cross c d hac had hcd] at det
  norm_num at det

/-- The unit-distance graph of any set in the Euclidean plane is free of 4-cliques. -/
public theorem cliqueFree_four (s : Set (EuclideanSpace ℝ (Fin 2))) :
    (unitDistanceGraph s).CliqueFree 4 := by
  classical
  intro T hT
  let e : Fin 4 ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using hT.card_eq)).symm
  let p (i : Fin 4) : Plane := (e i).val.val
  have unit (i j : Fin 4) (hij : i ≠ j) : dist (p i) (p j) = 1 :=
    hT.isClique (e i).property (e j).property (fun h => hij (e.injective (Subtype.ext h)))
  exact impossible (p 0) (p 1) (p 2) (p 3) (unit 0 1 (by decide)) (unit 0 2 (by decide))
    (unit 0 3 (by decide)) (unit 1 2 (by decide)) (unit 1 3 (by decide)) (unit 2 3 (by decide))

/-- At most five unordered pairs among four planar points can have distance one. -/
public theorem upper : UnitDistance.UpperBound 4 5 := by
  classical
  intro s hs
  let G := unitDistanceGraph (s : Set Plane)
  have no_top : G ≠ ⊤ := by
    intro ht
    have hf : G.CliqueFree 4 := cliqueFree_four _
    rw [ht] at hf
    exact hf univ ⟨fun _ _ _ _ h => (top_adj _ _).2 h, by simpa using hs⟩
  have h := card_lt_card (edgeFinset_ssubset_edgeFinset.mpr (lt_top_iff_ne_top.mpr no_top))
  have hcard : Fintype.card (s : Set Plane) = 4 := by simpa using hs
  rw [card_edgeFinset_top_eq_card_choose_two, hcard] at h
  change G.edgeSet.ncard ≤ 5
  rw [Set.ncard_eq_toFinset_card']
  change G.edgeFinset.card ≤ 5
  exact Nat.le_of_lt_succ h

end LeapsInBounds.Proofs.UnitDistanceFour
