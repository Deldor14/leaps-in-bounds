module

public import LeapsInBounds.Statements.Cage
import all LeapsInBounds.Proofs.MooreBound -- unfold the finite set of path starts
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# The cubic cage of girth seven has at least 24 vertices

At the Moore bound, the radius-three ball at every vertex is the whole
graph. We derive the diameter-three adjacency identity of Hoffman and
Singleton (1960, Section 6) by counting walks, then take traces modulo 7.
-/

namespace LeapsInBounds.Proofs.CageCubicSeven

open Finset SimpleGraph Matrix
open MooreBound (starts paths card_starts sum_card_paths mem_paths)

private abbrev V := Fin 22
private abbrev Mat := Matrix V V ℕ
private def J : Mat := Matrix.of fun _ _ => 1

private theorem short_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (hg : G.egirth = 7) (u v : V) :
    ∃ p : G.Walk u v, p.length ≤ 3 := by
  classical
  have hc := sum_card_paths hd (v := v) (F := ∅) (by simp) (by simp) (D := 3)
    (by rw [hg]; decide)
  rw [← card_starts (by rw [hg]; decide)] at hc
  have hf : starts G v ∅ 3 = univ := by
    apply Finset.eq_univ_of_card
    have hu := card_le_univ (starts G v ∅ 3)
    norm_num [Finset.sum_range_succ] at hc hu ⊢
    omega
  have hu : u ∈ starts G v ∅ 3 := hf ▸ mem_univ u
  simp only [starts, mem_image, mem_biUnion, mem_range, mem_paths] at hu
  obtain ⟨⟨w, p⟩, ⟨i, hi, hl, -, -⟩, rfl⟩ := hu
  change p.length = i at hl
  exact ⟨p, by omega⟩

/-- Along any edge there are at least five length-three walks, obtained by
inserting a backtrack at either endpoint. -/
private theorem three_walks (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) {v w : V} (h : G.Adj v w) :
    5 ≤ (G.adjMatrix ℕ ^ 3) v w := by
  classical
  let A : Mat := G.adjMatrix ℕ
  have hw : w ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr h
  have diag : (A ^ 2) w w = 3 := by
    simpa [A, pow_two, hd] using G.adjMatrix_mul_self_apply_self (α := ℕ) w
  have other (x : V) (hx : x ∈ (G.neighborFinset v).erase w) : 1 ≤ (A ^ 2) x w := by
    have hxv := ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)).symm
    rw [pow_two, show (A * A) x w = ∑ y ∈ G.neighborFinset x, A y w from
      G.adjMatrix_mul_apply A x w]
    have hs := Finset.single_le_sum (f := fun y => A y w) (fun _ _ => Nat.zero_le _)
      ((G.mem_neighborFinset _ _).mpr hxv)
    have hvw : A v w = 1 := by simp [A, SimpleGraph.adjMatrix_apply, h]
    rw [hvw] at hs
    exact hs
  have hs := Finset.sum_le_sum other
  change 5 ≤ (A ^ 3) v w
  rw [show A ^ 3 = G.adjMatrix ℕ * A ^ 2 by rw [← pow_succ'],
    G.adjMatrix_mul_apply, ← Finset.sum_erase_add _ _ hw, diag]
  have hc : ((G.neighborFinset v).erase w).card = 2 := by
    rw [Finset.card_erase_of_mem hw, G.card_neighborFinset_eq_degree, hd]
  simpa [hc] using Nat.add_le_add_right hs 3

private theorem walk_inequality (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (hdiam : ∀ u v, ∃ p : G.Walk u v, p.length ≤ 3) (v w : V) :
    let A : Mat := G.adjMatrix ℕ
    (J + (3 : ℕ) • (1 : Mat) + (5 : ℕ) • A) v w ≤ ((1 : Mat) + A + A ^ 2 + A ^ 3) v w := by
  classical
  dsimp only
  simp only [Matrix.add_apply, Matrix.smul_apply, J, Matrix.of_apply]
  simp only [nsmul_eq_mul]
  by_cases he : v = w
  · subst w
    have h2 : (G.adjMatrix ℕ ^ 2) v v = 3 := by
      rw [pow_two, G.adjMatrix_mul_self_apply_self, hd]
      rfl
    simp [h2]
  · by_cases ha : G.Adj v w
    · have h3 := three_walks G hd ha
      simp only [SimpleGraph.adjMatrix_apply, Matrix.one_apply, ite_eq_right he, ite_eq_left ha]
      omega
    · obtain ⟨p, hp⟩ := hdiam v w
      have hw : 0 < (G.adjMatrix ℕ ^ p.length) v w := by
        rw [G.adjMatrix_pow_apply_eq_card_walk]
        exact Fintype.card_pos_iff.mpr ⟨⟨p, rfl⟩⟩
      simp only [Matrix.one_apply, ite_eq_right he, SimpleGraph.adjMatrix_apply, ite_eq_right ha,
        Nat.mul_zero, add_zero, zero_add]
      generalize hlen : p.length = i at hp hw
      interval_cases i <;> simp_all [SimpleGraph.adjMatrix_apply] <;> omega

private theorem pow_mul_ones (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (n : ℕ) :
    G.adjMatrix ℕ ^ n * J = (3 ^ n : ℕ) • J := by
  have one_step : G.adjMatrix ℕ * J = (3 : ℕ) • J := by
    ext v w
    simp [G.adjMatrix_mul_apply, J, hd]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, one_step, smul_smul, pow_succ]

private theorem walk_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (hdiam : ∀ u v, ∃ p : G.Walk u v, p.length ≤ 3) :
    let A : Mat := G.adjMatrix ℕ
    1 + A + A ^ 2 + A ^ 3 = J + (3 : ℕ) • (1 : Mat) + (5 : ℕ) • A := by
  let A : Mat := G.adjMatrix ℕ
  let B : Mat := 1 + A + A ^ 2 + A ^ 3
  let C : Mat := J + (3 : ℕ) • (1 : Mat) + (5 : ℕ) • A
  change B = C
  have rows (n : ℕ) (v : V) : ∑ w, (A ^ n) v w = 3 ^ n := by
    have := congrFun (congrFun (pow_mul_ones G hd n) v) v
    simpa [Matrix.mul_apply, J, A] using this
  have r1 (v : V) : ∑ w, A v w = 3 := by simpa using rows 1 v
  have hsum (v : V) : ∑ w, B v w = ∑ w, C v w := by
    simp only [B, C, Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib]
    simp [Matrix.one_apply, ← Finset.mul_sum, r1, rows, J, V]
  apply Matrix.ext
  intro v w
  exact ((Finset.sum_eq_sum_iff_of_le (fun x _ => walk_inequality G hd hdiam v x)).mp
    (hsum v).symm w (mem_univ w)).symm

private theorem trace_recurrence (A : Mat) (k : ℕ)
    (hi : 1 + A + A ^ 2 + A ^ 3 = J + (3 : ℕ) • (1 : Mat) + (5 : ℕ) • A)
    (hJ : A ^ k * J = (3 ^ k : ℕ) • J) :
    (A ^ k).trace + (A ^ (k + 1)).trace + (A ^ (k + 2)).trace + (A ^ (k + 3)).trace =
      3 ^ k * 22 + 3 * (A ^ k).trace + 5 * (A ^ (k + 1)).trace := by
  have trJ : J.trace = 22 := by simp [J, Matrix.trace, Matrix.diag, V]
  have h := congrArg (fun M : Mat => Matrix.trace (A ^ k * M)) hi
  simp only [mul_add, Matrix.mul_smul, mul_one, hJ, Matrix.trace_add, Matrix.trace_smul, trJ] at h
  simp only [nsmul_eq_mul] at h
  rw [← pow_succ A k, ← pow_add A k 2, ← pow_add A k 3] at h
  exact h

private theorem residue : (528 : ZMod 7) ≠ (0 : ZMod 7) ^ 7 := by decide

/-- The cubic Moore graph of diameter three on 22 vertices does not exist. -/
public theorem no_cubic_diameter_three (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (hdiam : ∀ u v, ∃ p : G.Walk u v, p.length ≤ 3) : False := by
  let A : Mat := G.adjMatrix ℕ
  let t (k : ℕ) := Matrix.trace (A ^ k)
  have recurrence (k : ℕ) :
      t k + t (k + 1) + t (k + 2) + t (k + 3) =
        3 ^ k * 22 + 3 * t k + 5 * t (k + 1) :=
    trace_recurrence A k (walk_identity G hd hdiam) (pow_mul_ones G hd k)
  have t0 : t 0 = 22 := by simp [t, V]
  have t1 : t 1 = 0 := by simp [t, A]
  have t2 : t 2 = 66 := by
    simp [t, A, pow_two, Matrix.trace, Matrix.diag, G.adjMatrix_mul_self_apply_self, hd, V]
  have t7 : t 7 = 528 := by
    have h0 := recurrence 0
    have h1 := recurrence 1
    have h2 := recurrence 2
    have h3 := recurrence 3
    have h4 := recurrence 4
    norm_num at h0 h1 h2 h3 h4
    omega
  let f := Nat.castRingHom (ZMod 7)
  have tr7 : Matrix.trace (A.map f ^ 7) = f (t 7) := by
    rw [show A.map f = f.mapMatrix A by rfl, ← map_pow]
    exact (AddMonoidHom.map_trace f (A ^ 7)).symm
  have tr1 : Matrix.trace (A.map f) = 0 := by
    rw [← AddMonoidHom.map_trace, show Matrix.trace A = 0 from G.trace_adjMatrix ℕ, map_zero]
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have frob := ZMod.trace_pow_card (p := 7) (A.map f)
  rw [tr7, tr1, t7] at frob
  exact residue frob

/-- McGee's lower bound for cubic graphs of girth seven. -/
public theorem lower : Cage.LowerBound 3 7 24 := by
  intro m hm G hG
  classical
  have h22 : 22 ≤ m := by
    by_contra! h
    exact MooreBound.lower_3_7 m h G hG
  have hd (v : Fin m) : G.degree v = 3 := by
    rw [← hG.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have parity := G.sum_degrees_eq_twice_card_edges
  simp [hd] at parity
  have heq : m = 22 := by omega
  subst m
  exact no_cubic_diameter_three G hd (short_walk G hd hG.2)

end LeapsInBounds.Proofs.CageCubicSeven
