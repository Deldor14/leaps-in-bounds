module

public import LeapsInBounds.Statements.SnakeInTheBox
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Pi

/-!
# Induced paths in the three-dimensional cube

Count each induced edge in both directions. Each vertex of the cube has
three neighbors. For six vertices, at most six of their eighteen outgoing
adjacencies can end at the two omitted vertices. Thus at least twelve stay
inside, whereas an induced path on six vertices has only ten.
-/

namespace LeapsInBounds.Proofs.SnakeCubeThree

open Finset SnakeInTheBox

private abbrev Vertex := Fin 3 → Bool

private def weight (u v : Vertex) : ℕ := if hammingDist u v = 1 then 1 else 0

private def arcs (s t : Finset Vertex) : ℕ := ∑ u ∈ s, ∑ v ∈ t, weight u v

private theorem degree : ∀ u : Vertex, ∑ v : Vertex, weight u v = 3 := by decide +kernel

/-- Every six vertices of the three-cube induce at least six undirected edges,
counted here as twelve ordered adjacencies. -/
public theorem twelve_ordered_adjacencies (s : Finset (Fin 3 → Bool)) (hs : s.card = 6) :
    12 ≤ ∑ u ∈ s, ∑ v ∈ s, (if hammingDist u v = 1 then 1 else 0 : ℕ) := by
  change 12 ≤ arcs s s
  have total (a : Finset Vertex) : arcs a univ = a.card * 3 := by
    simp [arcs, degree]
  have symm (a b : Finset Vertex) : arcs a b = arcs b a := by
    unfold arcs
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
      simp only [weight, hammingDist_comm u v]
  have split (a b : Finset Vertex) : arcs a b + arcs a bᶜ = arcs a univ := by
    unfold arcs
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => sum_add_sum_compl b (weight u)
  have left := split s s
  have right := split sᶜ s
  rw [symm s sᶜ, total, hs] at left
  have hc : sᶜ.card = 2 := by simp [card_compl, hs, Fintype.card_pi]
  rw [total, hc] at right
  omega

/-- Every induced path in the three-cube has at most four edges. -/
public theorem upper : UpperBound 3 4 := by
  intro m p hp
  by_contra! h
  let ix : Fin 6 ↪ Fin (m + 1) := Fin.castLEEmb (by omega)
  let f : Fin 6 ↪ Vertex := ix.trans ⟨p, hp.1⟩
  have adj (i j : Fin 6) : hammingDist (f i) (f j) = 1 ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := hp.2 (ix i) (ix j)
  have lower := twelve_ordered_adjacencies (univ.map f) (by simp)
  simp_rw [sum_map, adj] at lower
  have path_count : (∑ i : Fin 6, ∑ j : Fin 6,
      (if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 : ℕ)) = 10 := by decide
  omega

end LeapsInBounds.Proofs.SnakeCubeThree
