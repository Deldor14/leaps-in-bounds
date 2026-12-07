module

public import LeapsInBounds.Proofs.DegreeDiameterMoore
import LeapsInBounds.Proofs.CageCubicSeven
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum

/-!
# Maximum order of a subcubic graph of diameter at most three

The Moore layer bounds from a vertex of degree r give ball size at most
1 + r + 2r + 4r. Thus a graph of order greater than 15 must be cubic.
Its order is even, and the cubic Moore graph on 22 vertices is impossible
by Hoffman and Singleton (1960, Section 6).
-/

namespace LeapsInBounds.Proofs.DegreeDiameterCubicThree

open Finset DegreeDiameterMoore
open SimpleGraph (card_neighborFinset_eq_degree card_neighborSet_eq_degree)

/-- A radius-three ball in a subcubic graph has at most 1 + 7 deg(v) vertices. -/
public theorem card_ball_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ w, G.degree w ≤ 3) (v : V) :
    (ball G v 3).card ≤ 1 + 7 * G.degree v := by
  have layer (i : ℕ) : (ball G v (i + 1) \ ball G v i).card + (ball G v i).card =
      (ball G v (i + 1)).card := by
    have h := card_sdiff_add_card_inter (ball G v (i + 1)) (ball G v i)
    rwa [inter_eq_right.mpr (ball_mono (Nat.le_succ i))] at h
  have h0 := card_ball_zero (G := G) v
  have h1 := card_le_card (layer_one_subset (G := G) v)
  rw [card_neighborFinset_eq_degree] at h1
  have h2 := card_layer_succ hdeg v 0
  have h3 := card_layer_succ hdeg v 1
  have l1 := layer 0
  have l2 := layer 1
  have l3 := layer 2
  norm_num at h2 h3 l1 l2 l3
  omega

/-- The known upper bound N(3,3) ≤ 20. -/
public theorem upper : DegreeDiameter.UpperBound 3 3 20 := by
  intro m G hG
  classical
  by_contra! h
  have bound := DegreeDiameterMoore.upper_3_3 m G hG
  obtain ⟨hdeg, hdiam⟩ := hG
  have hd (v : Fin m) : G.degree v ≤ 3 := by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have cubic (v : Fin m) : G.degree v = 3 := by
    have whole : ball G v 3 = univ := by
      ext w
      exact iff_of_true (mem_ball.mpr (hdiam w v)) (mem_univ w)
    have size := card_ball_three_le G hd v
    rw [whole, card_univ, Fintype.card_fin] at size
    have := hd v
    omega
  have parity := G.sum_degrees_eq_twice_card_edges
  simp [cubic] at parity
  have heq : m = 22 := by omega
  subst m
  exact CageCubicSeven.no_cubic_diameter_three G cubic hdiam

end LeapsInBounds.Proofs.DegreeDiameterCubicThree
