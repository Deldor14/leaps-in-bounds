module

public import LeapsInBounds.Proofs.DegreeDiameterMoore
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Maximum degree five and diameter two

Elspas's construction has 24 vertices. At orders 25 and 26 the
radius-two ball forces degree five everywhere. Handshaking excludes
25. At the Moore bound 26 the walk recurrence gives seventh trace
70720, which is not divisible by seven.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterFiveTwo

open Finset Matrix SimpleGraph DegreeDiameterMoore

private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℕ
private def J {m : ℕ} : Mat m := .of fun _ _ => 1
variable {m r : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
private abbrev A := G.adjMatrix ℕ

/-- Keeping the actual root degree improves the diameter-two Moore bound
at any vertex of less than the maximum degree. -/
public theorem order_le_at_vertex (hd : ∀ i, G.degree i ≤ r+1)
    (diam : ∀ u v, ∃ p : G.Walk u v, p.length ≤ 2) (v : Fin m) :
    m ≤ 1 + (r+1) * G.degree v := by
  have whole : ball G v 2 = univ := by
    ext w
    exact iff_of_true (mem_ball.mpr (diam w v)) (mem_univ w)
  have layer (k : ℕ) : (ball G v (k+1) \ ball G v k).card + (ball G v k).card =
      (ball G v (k+1)).card := by
    have h := card_sdiff_add_card_inter (ball G v (k+1)) (ball G v k)
    rwa [inter_eq_right.mpr (ball_mono (Nat.le_succ k))] at h
  have root := card_ball_zero (G := G) v
  have first := card_le_card (layer_one_subset (G := G) v)
  rw [card_neighborFinset_eq_degree] at first
  have second := card_layer_succ hd v 0
  have h0 := layer 0
  have h1 := layer 1
  norm_num at h0 h1 second
  rw [whole] at h1 second
  rw [card_univ, Fintype.card_fin] at h1
  have scale := Nat.mul_le_mul_left r first
  rw [Nat.add_mul, one_mul]
  omega

private lemma ones (reg : ∀ i, G.degree i = r+1) (k : ℕ) :
    A G ^ k * J = ((r+1)^k : ℕ) • J := by
  have step : A G * J = (r+1) • J := by ext i j; simp [A, J, reg]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, step, smul_smul, pow_succ]

private lemma cover (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ u v, ∃ p : G.Walk u v, p.length ≤ 2) (i j : Fin m) :
    (r • (1 : Mat m) + J : Mat m) i j ≤ (A G ^ 2 + A G) i j := by
  by_cases same : i = j
  · subst j
    have sq : (A G ^ 2) i i = r+1 := by rw [pow_two, G.adjMatrix_mul_self_apply_self, reg]; rfl
    change r * (1 : Mat m) i i + 1 ≤ (A G ^ 2) i i + A G i i
    rw [Matrix.one_apply_eq, sq]; simp [A]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right same,
      smul_zero, J, Matrix.of_apply, zero_add]
    by_cases edge : G.Adj i j
    · simp [A, edge]
    · obtain ⟨p,hp⟩ := diam i j
      have hw : 0 < (A G ^ p.length) i j := by
        rw [G.adjMatrix_pow_apply_eq_card_walk]; exact Fintype.card_pos_iff.mpr ⟨⟨p,rfl⟩⟩
      generalize hl : p.length = l at hp hw
      interval_cases l <;> simp_all [A, adjMatrix_apply]; omega

/-- The expected number of short walks between a given pair in a regular
graph of diameter two is a lower bound for its actual walk count. -/
public theorem cover_entry (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ u v, ∃ p : G.Walk u v, p.length ≤ 2) (i j : Fin m) :
    r * (1 : Matrix (Fin m) (Fin m) ℕ) i j + 1 ≤ ((G.adjMatrix ℕ)^2) i j + G.adjMatrix ℕ i j :=
  cover G reg diam i j

/-- All walks of a given length from a vertex of a regular graph. -/
public theorem row_count (reg : ∀ i, G.degree i = r+1) (k : ℕ) (i : Fin m) :
    ∑ j, ((G.adjMatrix ℕ)^k) i j = (r+1)^k := by
  have h := congrFun (congrFun (ones G reg k) i) i
  simpa [Matrix.mul_apply, J] using h

/-- At the diameter-two Moore bound, the traces of all adjacency powers
satisfy this recurrence, without a choice of eigenvalues. -/
public theorem moore_trace_recurrence (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ u v, ∃ p : G.Walk u v, p.length ≤ 2) (order : m = (r+1)^2+1) (k : ℕ) :
    ((G.adjMatrix ℕ)^(k+2)).trace + ((G.adjMatrix ℕ)^(k+1)).trace =
      r*((G.adjMatrix ℕ)^k).trace + (r+1)^k*m := by
  have rows := row_count G reg
  have r1 (i : Fin m) : ∑ j, A G i j = r+1 := by simpa using rows 1 i
  have eqrow (i : Fin m) : ∑ j, (r • (1 : Mat m) + J : Mat m) i j = ∑ j, (A G ^ 2 + A G) i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib]
    rw [rows 2 i, r1 i]
    simp [Matrix.one_apply, J, order]
    ring
  have hi : A G ^ 2 + A G = r • (1 : Mat m) + J := by
    ext i j
    exact ((Finset.sum_eq_sum_iff_of_le (fun x _ => cover G reg diam i x)).mp
      (eqrow i) j (mem_univ j)).symm
  have h := congrArg (fun M : Mat m => (A G ^ k * M).trace) hi
  have trJ : (J : Mat m).trace = m := by simp [J, Matrix.trace, Matrix.diag]
  simp only [mul_add, ← pow_add, ← pow_succ, Matrix.mul_smul, mul_one, ones G reg,
    Matrix.trace_add, Matrix.trace_smul, trJ] at h
  simpa [A] using h

private lemma residue : (70720 : ZMod 7) ≠ 0 := by decide

private lemma exclude_26 (G : SimpleGraph (Fin 26)) [DecidableRel G.Adj]
    (reg : ∀ i, G.degree i = 5) (diam : ∀ u v, ∃ p : G.Walk u v, p.length ≤ 2) : False := by
  let t (j : ℕ) := (A G ^ j).trace
  have recurrence (j : ℕ) : t (j+2) + t (j+1) = 4*t j + 5^j*26 :=
    moore_trace_recurrence G (r := 4) reg diam (by decide) j
  have t0 : t 0 = 26 := by simp [t]
  have t1 : t 1 = 0 := by simp [t,A]
  have h0 := recurrence 0
  have h1 := recurrence 1
  have h2 := recurrence 2
  have h3 := recurrence 3
  have h4 := recurrence 4
  have h5 := recurrence 5
  norm_num [t0,t1] at h0 h1 h2 h3 h4 h5
  have t7 : t 7 = 70720 := by omega
  let f := Nat.castRingHom (ZMod 7)
  have mapped : (f.mapMatrix (A G) ^ 7).trace = f (t 7) := by
    rw [← map_pow]; exact (AddMonoidHom.map_trace f (A G ^ 7)).symm
  have tr0 : (f.mapMatrix (A G)).trace = 0 := by
    change ((A G).map f).trace = 0
    rw [← AddMonoidHom.map_trace, G.trace_adjMatrix ℕ, map_zero]
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have frob := ZMod.trace_pow_card (p := 7) (f.mapMatrix (A G))
  rw [mapped, tr0, zero_pow (by decide : 7 ≠ 0), t7] at frob
  exact residue frob

/-- The order of a graph of maximum degree five and diameter two is at most 24. -/
public theorem upper : DegreeDiameter.UpperBound 5 2 24 := by
  intro m G hG
  classical
  by_contra! h
  have moore := DegreeDiameterMoore.upper_5_2 m G hG
  obtain ⟨hd,diam⟩ := hG
  have deg (i : Fin m) : G.degree i ≤ 5 := by
    refine le_trans (le_of_eq ?_) (hd i)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have reg (i : Fin m) : G.degree i = 5 := by
    have := order_le_at_vertex G (r := 4) deg diam i
    have bound := deg i
    omega
  have even := G.sum_degrees_eq_twice_card_edges
  simp [reg] at even
  obtain rfl : m = 26 := by omega
  exact exclude_26 G reg diam

end LeapsInBounds.Proofs.DegreeDiameterFiveTwo
