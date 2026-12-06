module

public import LeapsInBounds.Proofs.DegreeDiameterMoore
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Diameter-two graphs with maximum degree congruent to four modulo five

For order n equal to d² or d²+1, the graph is regular. The excess of the
two-step walk counts is a symmetric matrix with row sum e = d²+1−n.
It vanishes or is a matching of nonadjacent pairs. Taking traces gives
tr(A⁵) + 4en = n(d(d−1)² + de), contradicting the finite-field trace
identity when d ≡ 4 modulo 5.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterModFive

open Finset Matrix DegreeDiameterMoore
open SimpleGraph (card_neighborFinset_eq_degree card_neighborSet_eq_degree)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ
private def J {n : ℕ} : Mat n := Matrix.of fun _ _ => 1

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
private abbrev A := G.adjMatrix ℕ

/-- Walks of length one or two in excess of the degree diagonal and
the one connection required for every distinct pair. -/
private def P (r : ℕ) : Mat n := .of fun i j =>
  ((A G ^ 2) i j + A G i j) - (r * (1 : Mat n) i j + 1)

variable {r : ℕ}

private lemma square_diag (hd : ∀ i, G.degree i = r + 1) (i : Fin n) : (A G ^ 2) i i = r + 1 := by
  rw [pow_two, G.adjMatrix_mul_self_apply_self, hd]
  rfl

private lemma walk_identity (hd : ∀ i, G.degree i = r + 1)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 2) :
    A G ^ 2 + A G = r • (1 : Mat n) + J + P G r := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, P, J]
  change (A G ^ 2) i j + A G i j = r * (1 : Mat n) i j + 1 + _
  apply (Nat.add_sub_of_le ?_).symm
  by_cases h : i = j
  · subst j
    simp [square_diag G hd]
  · simp only [Matrix.one_apply, ite_eq_right h, Nat.mul_zero, zero_add]
    by_cases ha : G.Adj i j
    · simp [A, ha]
    · obtain ⟨p, hp⟩ := diam i j
      have hw : 0 < (A G ^ p.length) i j := by
        rw [G.adjMatrix_pow_apply_eq_card_walk]
        exact Fintype.card_pos_iff.mpr ⟨⟨p, rfl⟩⟩
      generalize hl : p.length = l at hp hw
      interval_cases l <;> simp_all [A, SimpleGraph.adjMatrix_apply]; omega

private lemma P_symm (r : ℕ) (i j : Fin n) : P G r i j = P G r j i := by
  have ha := G.isSymm_adjMatrix (α := ℕ)
  have h2 := (ha.pow 2).apply i j
  simp only [P, Matrix.of_apply, A]
  rw [ha.apply i j, h2]
  by_cases h : i = j
  · subst j; rfl
  · simp [h, Ne.symm h]

private lemma P_diag (hd : ∀ i, G.degree i = r + 1) (i : Fin n) : P G r i i = 0 := by
  simp [P, square_diag G hd, A]

private lemma pow_mul_ones (hd : ∀ i, G.degree i = r + 1) (k : ℕ) :
    A G ^ k * J = ((r + 1) ^ k : ℕ) • J := by
  have step : A G * J = (r + 1) • J := by
    ext i j
    simp [A, G.adjMatrix_mul_apply, J, hd]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, step, smul_smul, pow_succ]

private lemma defect_rows (hd : ∀ i, G.degree i = r + 1)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 2) (i : Fin n) :
    ∑ j, P G r i j = ((r + 1) ^ 2 + 1 - n) := by
  have rows (k : ℕ) : ∑ j, (A G ^ k) i j = (r + 1) ^ k := by
    have := congrFun (congrFun (pow_mul_ones G hd k) i) i
    simpa [Matrix.mul_apply, J] using this
  have r1 : ∑ j, A G i j = r + 1 := by simpa using rows 1
  have h := congrArg (fun M : Mat n => ∑ j, M i j) (walk_identity G hd diam)
  simp only [Matrix.add_apply, Matrix.smul_apply, sum_add_distrib] at h
  rw [rows 2, r1] at h
  simp [J, Matrix.one_apply] at h
  omega

private lemma two_entries (P : Mat n) {e : ℕ} (rows : ∀ i, ∑ j, P i j = e)
    (i j k : Fin n) (ne : j ≠ k) : P i j + P i k ≤ e := by
  rw [← rows i]
  have sub : ({j, k} : Finset (Fin n)) ⊆ univ := subset_univ _
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := P i) sub (fun _ _ _ => Nat.zero_le _)
  simpa [ne] using this

/-- A symmetric nonnegative integer matrix of constant row sum e ≤ 1 squares
to eI. For e = 1 this is the involution matching each vertex to its repeat. -/
private lemma defect_square (Q : Mat n) (sym : ∀ i j, Q i j = Q j i)
    {e : ℕ} (he : e ≤ 1) (rows : ∀ i, ∑ j, Q i j = e) :
    Q ^ 2 = e • (1 : Mat n) := by
  ext i j
  rw [pow_two, Matrix.mul_apply]
  by_cases h : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, nsmul_eq_mul, mul_one]
    rw [← rows i]
    apply sum_congr rfl
    intro k _
    rw [sym k i]
    have hk := Finset.single_le_sum (f := Q i) (fun _ _ => Nat.zero_le _) (mem_univ k)
    rw [rows] at hk
    rcases (by omega : Q i k = 0 ∨ Q i k = 1) with a | a <;> simp [a]
  · simp only [Matrix.smul_apply, Matrix.one_apply, ite_eq_right h, nsmul_eq_mul, mul_zero]
    apply sum_eq_zero
    intro k _
    rw [sym i k]
    have := two_entries Q rows k i j h
    rcases (by omega : Q k i = 0 ∨ Q k j = 0) with a | a <;> simp [a]

private lemma two_step {i j k : Fin n} (h : G.Adj i k) (h' : G.Adj k j) :
    1 ≤ (A G ^ 2) i j := by
  rw [pow_two, G.adjMatrix_mul_apply]
  have s := Finset.single_le_sum (f := fun u => A G u j) (fun _ _ => Nat.zero_le _)
    ((G.mem_neighborFinset i k).mpr h)
  simpa [A, h'] using s

/-- A repeated adjacent pair would have a common neighbor. Its triangle
would give two positive entries in a single row of the defect matrix. -/
private lemma adjacent_defect_zero {e : ℕ} (he : e ≤ 1) (rows : ∀ i, ∑ j, P G r i j = e)
    {i j : Fin n} (hij : G.Adj i j) : P G r i j = 0 := by
  have edge {v w : Fin n} (h : G.Adj v w) : P G r v w = (A G ^ 2) v w := by
    simp [P, A, Matrix.one_apply, h.ne, h]
  rw [edge hij]
  by_contra! h
  have hs : 0 < ∑ k ∈ G.neighborFinset i, A G k j := by
    simpa only [pow_two, G.adjMatrix_mul_apply, Nat.pos_iff_ne_zero] using h
  obtain ⟨k, hk, hkj⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs
  have hik := (G.mem_neighborFinset i k).mp hk
  have hkj' : G.Adj k j := by
    by_contra hn
    simp [A, hn] at hkj
  have both := two_entries (P G r) rows i k j hkj'.ne
  rw [edge hik, edge hij] at both
  have h2 := two_step G hij hkj'.symm
  omega

private lemma trace_five (B Q : Mat n) (r e : ℕ)
    (hi : B ^ 2 + B = r • (1 : Mat n) + J + Q)
    (hJ : ∀ k : ℕ, B ^ k * J = ((r + 1) ^ k : ℕ) • J)
    (hJQ : J * Q = e • J) (hQQ : Q ^ 2 = e • (1 : Mat n))
    (tb : B.trace = 0) (tq : Q.trace = 0) (tbq : (B * Q).trace = 0) :
    (B ^ 5).trace + 4 * e * n = n * ((r + 1) * r ^ 2 + (r + 1) * e) := by
  have base (k : ℕ) : B ^ (k + 2) + B ^ (k + 1) =
      r • B ^ k + ((r + 1) ^ k : ℕ) • J + B ^ k * Q := by
    calc _ = B ^ k * (B ^ 2 + B) := by
           rw [mul_add, ← pow_add B k 2, ← pow_succ B k]
         _ = _ := by rw [hi, mul_add, mul_add, Matrix.mul_smul, mul_one, hJ]
  have trJ : (J : Mat n).trace = n := by simp [J, Matrix.trace, Matrix.diag]
  -- Take traces both directly and after right multiplication by Q.
  let t (i : ℕ) := (B ^ i).trace
  let s (i : ℕ) := (B ^ i * Q).trace
  have pure (k : ℕ) : t (k + 2) + t (k + 1) = r * t k + (r + 1) ^ k * n + s k := by
    have h := congrArg Matrix.trace (base k)
    simp only [Matrix.trace_add, Matrix.trace_smul, trJ] at h
    exact h
  have mixed (k : ℕ) : s (k + 2) + s (k + 1) = r * s k + (r + 1) ^ k * (e * n) + e * t k := by
    have h := congrArg (fun M : Mat n => (M * Q).trace) (base k)
    simp only [add_mul, Matrix.smul_mul, hJQ, Matrix.mul_assoc (B ^ k) Q Q,
      ← pow_two Q, hQQ, Matrix.mul_smul, mul_one, Matrix.trace_add, Matrix.trace_smul, trJ] at h
    exact h
  have t0 : t 0 = n := by simp [t]
  have t1 : t 1 = 0 := by simpa [t] using tb
  have s0 : s 0 = 0 := by simpa [s] using tq
  have s1 : s 1 = 0 := by simpa [s] using tbq
  have p0 := pure 0
  have p1 := pure 1
  have p2 := pure 2
  have p3 := pure 3
  have m0 := mixed 0
  have m1 := mixed 1
  change t 5 + 4 * e * n = n * ((r + 1) * r ^ 2 + (r + 1) * e)
  norm_num [t0, t1, s0, s1] at p0 p1 p2 p3 m0 m1
  zify at p0 p1 p2 p3 m0 m1 ⊢
  linear_combination p3 - p2 + (r + 1 : ℤ) * p1 - (2 * r + 1 : ℤ) * p0 + m1 - 2 * m0

private lemma residues : ((3 + 1 : ZMod 5) ^ 2 = 1) ∧
    ((3 + 1 : ZMod 5) ^ 2 + 1 = 2) ∧ ((3 + 1 : ZMod 5) * 3 ^ 2 = 1) := by decide

private lemma exclude (hd : ∀ i, G.degree i = r + 1) (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 2)
    (modulus : (r + 1) % 5 = 4) (ord : n = (r + 1) ^ 2 ∨ n = (r + 1) ^ 2 + 1) : False := by
  let e := ((r + 1) ^ 2 + 1 - n)
  have he : e ≤ 1 := by dsimp [e]; omega
  have rows := defect_rows G hd diam
  have hJQ : J * P G r = e • J := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul, Matrix.smul_apply, nsmul_eq_mul,
      mul_one]
    change ∑ k, P G r k j = ((r + 1) ^ 2 + 1 - n)
    calc _ = ∑ k, P G r j k := sum_congr rfl fun k _ => P_symm G r k j
         _ = _ := rows j
  have tq : (P G r).trace = 0 := by simp [Matrix.trace, Matrix.diag, P_diag G hd]
  have tbq : (A G * P G r).trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change (A G * P G r) i i = 0
    rw [G.adjMatrix_mul_apply]
    apply Finset.sum_eq_zero
    intro j hj
    exact adjacent_defect_zero G he rows ((G.mem_neighborFinset i j).mp hj).symm
  have h5 := trace_five (A G) (P G r) r e (walk_identity G hd diam)
    (pow_mul_ones G hd) hJQ (defect_square (P G r) (P_symm G r) he rows)
    (G.trace_adjMatrix ℕ) tq tbq
  let f := Nat.castRingHom (ZMod 5)
  have reduce : (f.mapMatrix (A G) ^ 5).trace = f ((A G ^ 5).trace) := by
    rw [← map_pow]
    exact (AddMonoidHom.map_trace f (A G ^ 5)).symm
  have tr0 : (f.mapMatrix (A G)).trace = 0 := by
    change ((A G).map f).trace = 0
    rw [← AddMonoidHom.map_trace, G.trace_adjMatrix ℕ, map_zero]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have frob := ZMod.trace_pow_card (p := 5) (f.mapMatrix (A G))
  rw [reduce, tr0, zero_pow (by decide : 5 ≠ 0)] at frob
  have hr : (r : ZMod 5) = 3 := by
    change (r : ZMod 5) = ((3 : ℕ) : ZMod 5)
    apply (ZMod.natCast_eq_natCast_iff' r 3 5).mpr
    omega
  have hn : (n : ZMod 5) = 1 ∨ (n : ZMod 5) = 2 := by
    rcases ord with h | h <;> rw [h] <;> push_cast <;> rw [hr]
    · exact Or.inl residues.1
    · exact Or.inr residues.2.1
  have modtrace := congrArg f h5
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat] at modtrace
  rw [frob] at modtrace
  change 0 + 4 * (e : ZMod 5) * n = (n : ZMod 5) * ((r + 1) * r ^ 2 + (r + 1) * e) at modtrace
  rw [hr] at modtrace
  rw [residues.2.2] at modtrace
  rcases hn with h | h <;> rw [h] at modtrace <;> ring_nf at modtrace <;> grind

/-- For d ≡ 4 (mod 5), neither of the largest two orders in the diameter-two
Moore bound is possible. -/
public theorem upper (d : ℕ) (modulus : d % 5 = 4) : DegreeDiameter.UpperBound d 2 (d ^ 2 - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  intro m G hG
  classical
  by_contra! h
  have moore := DegreeDiameterMoore.upper (r + 1) 2 m G hG
  simp [Finset.sum_range_succ] at moore
  have ord : m = (r + 1) ^ 2 ∨ m = (r + 1) ^ 2 + 1 := by
    have ub : m ≤ (r + 1) ^ 2 + 1 := by nlinarith
    omega
  obtain ⟨hdeg, hdiam⟩ := hG
  have hd (v : Fin m) : G.degree v ≤ r + 1 := by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have reg (v : Fin m) : G.degree v = r + 1 := by
    have whole : ball G v 2 = univ := by
      ext w
      exact iff_of_true (mem_ball.mpr (hdiam w v)) (mem_univ w)
    have layer (i : ℕ) : (ball G v (i + 1) \ ball G v i).card + (ball G v i).card =
        (ball G v (i + 1)).card := by
      have hh := card_sdiff_add_card_inter (ball G v (i + 1)) (ball G v i)
      rwa [inter_eq_right.mpr (ball_mono (Nat.le_succ i))] at hh
    have l0 := card_ball_zero (G := G) v
    have l1 := card_le_card (layer_one_subset (G := G) v)
    rw [card_neighborFinset_eq_degree] at l1
    have l2 := card_layer_succ hd v 0
    have q1 := layer 0
    have q2 := layer 1
    norm_num at q1 q2 l2
    rw [whole] at l2 q2
    rw [card_univ, Fintype.card_fin] at q2
    have hv := hd v
    by_contra! ne
    have small : G.degree v ≤ r := by omega
    have hfirst : (ball G v 1 \ ball G v 0).card ≤ r := l1.trans small
    have hlast := Nat.mul_le_mul_left r hfirst
    have hr : 2 ≤ r := by omega
    have hsize : m ≤ 1 + r + r * r := by omega
    have low : (r + 1) ^ 2 ≤ m := by omega
    nlinarith
  exact exclude G reg hdiam modulus ord

public theorem upper_9_2 : DegreeDiameter.UpperBound 9 2 80 := upper 9 (by decide)
public theorem upper_14_2 : DegreeDiameter.UpperBound 14 2 195 := upper 14 (by decide)
public theorem upper_19_2 : DegreeDiameter.UpperBound 19 2 360 := upper 19 (by decide)

end LeapsInBounds.Proofs.DegreeDiameterModFive
