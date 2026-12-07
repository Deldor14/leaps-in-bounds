module

public import LeapsInBounds.Statements.UnitDistance
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Data.Finset.Card

/-!
# Five points determine at most seven unit distances

Two distinct unit circles meet in at most two points. Hence two vertices of
a planar unit-distance graph cannot have three distinct common neighbours.
On five vertices deleting at most two edges always leaves a complete
bipartite subgraph with parts of size two and three.
-/

namespace LeapsInBounds.Proofs.UnitDistanceFive

open SimpleGraph Finset UnitDistance
open scoped Sym2

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Any third common neighbour of distinct planar points equals one of two
given distinct common neighbours. -/
public theorem common_unit_neighbour {a b x y z : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hxy : x ≠ y)
    (hxa : dist x a = 1) (hya : dist y a = 1) (hza : dist z a = 1)
    (hxb : dist x b = 1) (hyb : dist y b = 1) (hzb : dist z b = 1) :
    z = x ∨ z = y :=
  EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hxy
    hxa hya hza hxb hyb hzb

/-- Two forbidden pairs can both be placed inside the parts of a 2+3
partition. It suffices to check their endpoints in the fixed set of five
labels, independently of any graph or point configuration. -/
private theorem avoiding_cut (m n : Sym2 (Fin 5)) :
    ∃ i j : Fin 5, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j →
      s(k,i) ≠ m ∧ s(k,i) ≠ n ∧ s(k,j) ≠ m ∧ s(k,j) ≠ n := by
  obtain ⟨⟨a,b⟩, rfl⟩ := Sym2.mk_surjective m
  obtain ⟨⟨c,d⟩, rfl⟩ := Sym2.mk_surjective n
  revert a b c d
  decide +kernel

/-- If at most two edges are missing, two vertices are joined to all three
remaining vertices. -/
private theorem common_three (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hG : 8 ≤ G.edgeFinset.card) :
    ∃ i j : Fin 5, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → G.Adj k i ∧ G.Adj k j := by
  classical
  let K := (⊤ : SimpleGraph (Fin 5)).edgeFinset
  let missing := K \ G.edgeFinset
  have hK : K.card = 10 := by
    dsimp only [K]
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hsmall : missing.card ≤ 2 := by
    have hsub : G.edgeFinset ⊆ K := edgeFinset_mono le_top
    dsimp [missing]
    rw [card_sdiff_of_subset hsub, hK]
    omega
  obtain ⟨M, hM, _, hc⟩ := exists_subsuperset_card_eq
    (show missing ⊆ K from sdiff_subset) hsmall (by omega : 2 ≤ K.card)
  obtain ⟨m, n, _, rfl⟩ := card_eq_two.mp hc
  obtain ⟨i, j, hij, hcut⟩ := avoiding_cut m n
  refine ⟨i, j, hij, fun k hki hkj => ?_⟩
  have edge {u v : Fin 5} (hne : u ≠ v) (hm : s(u,v) ≠ m) (hn : s(u,v) ≠ n) : G.Adj u v := by
    by_contra hno
    have htop : s(u,v) ∈ K := mem_edgeFinset.mpr ((top_adj u v).mpr hne)
    have hmiss : s(u,v) ∈ missing := mem_sdiff.mpr ⟨htop, fun h => hno (mem_edgeFinset.mp h)⟩
    simpa [hm, hn] using hM hmiss
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hcut k hki hkj
  exact ⟨edge hki h₁ h₂, edge hkj h₃ h₄⟩

/-- At most seven unordered pairs among five planar points can have distance one. -/
public theorem upper : UnitDistance.UpperBound 5 7 := by
  classical
  intro s hs
  let G := unitDistanceGraph (s : Set Plane)
  let e : Fin 5 ≃ (s : Set Plane) := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  let H := G.comap e
  change G.edgeSet.ncard ≤ 7
  rw [Set.ncard_eq_toFinset_card']
  change G.edgeFinset.card ≤ 7
  rw [← (Iso.comap e G).card_edgeFinset_eq]
  change H.edgeFinset.card ≤ 7
  by_contra h
  obtain ⟨i, j, hij, hall⟩ := common_three H (by omega)
  let T := ((univ : Finset (Fin 5)).erase i).erase j
  have hc : T.card = 3 := by
    simp [T, card_erase_of_mem, hij.symm]
  obtain ⟨x, y, z, hxy, hxz, hyz, hT⟩ := card_eq_three.mp hc
  have near (k : Fin 5) (hk : k ∈ T) : H.Adj k i ∧ H.Adj k j := by
    have hmem := mem_erase.mp hk
    exact hall k (mem_erase.mp hmem.2).1 hmem.1
  have hx := near x (by simp [hT])
  have hy := near y (by simp [hT])
  have hz := near z (by simp [hT])
  have inj : Function.Injective (fun k : Fin 5 => (e k).val) := Subtype.val_injective.comp e.injective
  rcases common_unit_neighbour (inj.ne hij) (inj.ne hxy) hx.1 hy.1 hz.1 hx.2 hy.2 hz.2 with he | he
  · exact hxz (inj he).symm
  · exact hyz (inj he).symm

end LeapsInBounds.Proofs.UnitDistanceFive
