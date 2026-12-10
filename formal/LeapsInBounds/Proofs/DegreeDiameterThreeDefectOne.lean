module

public import LeapsInBounds.Proofs.DegreeDiameterThreeIrreducible
import all LeapsInBounds.Proofs.DegreeDiameterSmallDefect
import LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Excluding order 52 in degree four and diameter three

The short nonbacktracking walks cover every ordered pair. At defect one
their excess is a symmetric permutation matrix. A trace identity over
the field of five elements rules out the resulting matrix equation.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterThreeDefectOne

open Matrix Finset SimpleGraph Polynomial
private abbrev Mat (R : Type) := Matrix (Fin 52) (Fin 52) R
private def J (R : Type) [One R] : Mat R := .of fun _ _ => 1
variable (G : SimpleGraph (Fin 52)) [DecidableRel G.Adj]
private abbrev A := G.adjMatrix ℕ

private lemma cover (reg : ∀ i, G.degree i = 4)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 3) (i j : Fin 52) :
    6 * A G i j + 3 * (1 : Mat ℕ) i j + 1 ≤ (A G ^ 3) i j + (A G ^ 2) i j := by
  have sq (v : Fin 52) : (A G ^ 2) v v = 4 := by
    rw [pow_two, G.adjMatrix_mul_self_apply_self, reg]; rfl
  by_cases same : i = j
  · subst j
    simp [A, sq]
  simp only [Matrix.one_apply_ne same, mul_zero, add_zero]
  by_cases edge : G.Adj i j
  · have hj : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr edge
    have low (v : Fin 52) (hv : v ∈ (G.neighborFinset i).erase j) :
        1 ≤ (A G ^ 2) v j := by
      have vi := ((G.mem_neighborFinset i v).mp (Finset.mem_of_mem_erase hv)).symm
      rw [pow_two, G.adjMatrix_mul_apply]
      have h := Finset.single_le_sum (f := fun u => A G u j) (fun u _ => Nat.zero_le _)
        ((G.mem_neighborFinset v i).mpr vi)
      simpa [A,edge] using h
    have h := Finset.sum_le_sum low
    have ha := Finset.sum_erase_add (G.neighborFinset i) (fun u => (A G ^ 2) u j) hj
    rw [sq] at ha
    simp [Finset.card_erase_of_mem hj,reg] at h
    rw [show (3 : ℕ) = 2+1 from rfl, pow_succ', G.adjMatrix_mul_apply]
    have aij : A G i j = 1 := by simp [A,edge]
    omega
  · obtain ⟨p,hp⟩ := diam i j
    have hw : 0 < (A G ^ p.length) i j := by
      rw [G.adjMatrix_pow_apply_eq_card_walk]; exact Fintype.card_pos_iff.mpr ⟨⟨p,rfl⟩⟩
    generalize hl : p.length = l at hp hw
    interval_cases l <;> simp_all [A, adjMatrix_apply] <;> omega

private def excess : Mat ℕ := .of fun i j =>
  (A G ^ 3) i j + (A G ^ 2) i j - (6 * A G i j + 3 * (1 : Mat ℕ) i j + 1)

private lemma base (reg : ∀ i, G.degree i = 4)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 3) :
    A G ^ 3 + A G ^ 2 = 6 • A G + 3 • (1 : Mat ℕ) + J ℕ + excess G := by
  ext i j
  exact (Nat.add_sub_of_le (cover G reg diam i j)).symm

private lemma symm_excess (i j : Fin 52) : excess G i j = excess G j i := by
  have h := G.isSymm_adjMatrix (α := ℕ)
  simp only [excess,Matrix.of_apply,A]
  rw [h.apply i j, (h.pow 3).apply i j, (h.pow 2).apply i j]
  by_cases same : i = j
  · subst j; rfl
  · simp [same,Ne.symm same]

private lemma row_excess (reg : ∀ i, G.degree i = 4)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 3) (i : Fin 52) :
    ∑ j, excess G i j = 1 := by
  have rows := DegreeDiameterFiveTwo.row_count G (r := 3) reg
  have r1 : ∑ j, A G i j = 4 := by simpa using rows 1 i
  have h := congrArg (fun M : Mat ℕ => ∑ j, M i j) (base G reg diam)
  simp only [Matrix.add_apply, Finset.sum_add_distrib] at h
  change _ = (∑ j, 6 * A G i j) + (∑ j, 3 * (1 : Mat ℕ) i j) + _ + _ at h
  simp only [← Finset.mul_sum] at h
  rw [rows 3 i, rows 2 i, r1] at h
  simp [J,Matrix.one_apply] at h
  omega

private noncomputable def F : (ZMod 5)[X] := X^3 + X^2 - 6*X - 3

/-- Modulo the annihilator, the first three Frobenius powers have a
particularly simple sum. The quotient is included to make the check small. -/
private lemma polynomial_identity :
    X^25 + X^5 + X + 1 - (F^2 - 1) =
      (1 + 2*X + 2*X^2 + 2*X^3 + 2*X^4 + 4*X^5 + 2*X^7 + 4*X^8 + X^9 + 2*X^10 + 4*X^11 + 2*X^13 + 4*X^14 + 3*X^15 + 3*X^16 + 2*X^17 + X^18) *
        ((X - 4) * (F^2 - 1)) := by
  have h : X^25 + X^5 + X + 1 - (F^2 - 1) =
      (1 + 2*X + 2*X^2 + 2*X^3 + 2*X^4 + 4*X^5 + 2*X^7 + 4*X^8 + X^9 + 2*X^10 + 4*X^11 + 2*X^13 + 4*X^14 + 3*X^15 + 3*X^16 + 2*X^17 + X^18) * ((X - 4) * (F^2 - 1)) +
        5 * (5 + 33*X + 78*X^2 + 84*X^3 + 57*X^4 + 66*X^5 + 99*X^6 + 37*X^7 - 4*X^8 + 136*X^9 + 82*X^10 + 6*X^11 + 108*X^12 + 50*X^13 - 7*X^14 + 148*X^15 + 143*X^16 + 54*X^17 + 36*X^18 - 27*X^20 - 19*X^21 + 3*X^22 + 4*X^23) := by unfold F; ring
  have five : (5 : (ZMod 5)[X]) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 5 →+* (ZMod 5)[X])
      (by decide : (5 : ZMod 5) = 0)
  simpa only [five,zero_mul,add_zero] using h

private lemma residue : (0 + 0 + 0 + 52 : ZMod 5) ≠ (54 : ℕ) • (52 : ZMod 5) := by decide

private lemma exclude (reg : ∀ i, G.degree i = 4)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 3) : False := by
  let f := Nat.castRingHom (ZMod 5)
  let B := f.mapMatrix (A G)
  let Q := f.mapMatrix (excess G)
  let U := J (ZMod 5)
  have mapJ : f.mapMatrix (J ℕ) = U := by ext i j; rfl
  have BQ : aeval B F = U + Q := by
    have h := congrArg f.mapMatrix (base G reg diam)
    simp only [map_add, map_nsmul, map_one, map_pow, mapJ] at h
    change B^3 + B^2 = 6 • B + 3 • (1 : Mat (ZMod 5)) + U + Q at h
    simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_one] at h
    simp only [F, map_sub, map_mul, map_add, map_pow, aeval_X, map_ofNat]
    rw [h]
    abel
  have Q2 : Q^2 = 1 := by
    have h := DegreeDiameterSmallDefect.matching (excess G) (symm_excess G)
      (e := 1) (by decide) (row_excess G reg diam)
    change (f.mapMatrix (excess G))^2 = 1
    rw [← map_pow, h,one_smul,map_one]
  have QU : Q * U = U := by
    have h : excess G * J ℕ = J ℕ := by
      ext i j; simpa [Matrix.mul_apply, J] using row_excess G reg diam i
    simpa only [map_mul,mapJ] using congrArg f.mapMatrix h
  have UQ : U * Q = U := by
    have h : J ℕ * excess G = J ℕ := by
      ext i j
      simp only [Matrix.mul_apply, J, Matrix.of_apply,one_mul]
      exact (sum_congr rfl fun k _ => symm_excess G k j).trans (row_excess G reg diam j)
    simpa only [map_mul,mapJ] using congrArg f.mapMatrix h
  have U2 : U*U = 52 • U := by
    ext i j
    simp [U,J,Matrix.mul_apply]
  have BU : B*U = 4 • U := by
    have h : A G * J ℕ = 4 • J ℕ := by ext i j; simp [A,J,reg]
    simpa only [map_mul,map_nsmul,mapJ] using congrArg f.mapMatrix h
  have square : aeval B (F^2-1) = 54 • U := by
    rw [map_sub,map_pow,map_one,BQ,pow_two,add_mul,mul_add,mul_add,U2,UQ,QU,
      ← pow_two,Q2]
    module
  have ann : aeval B ((X-4)*(F^2-1)) = 0 := by
    rw [map_mul,map_sub,aeval_X,map_ofNat,square,sub_mul,Matrix.mul_smul,BU,
      Matrix.mul_smul]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, sub_self]
  have h := congrArg (aeval B) polynomial_identity
  rw [map_mul,ann,mul_zero,map_sub,square] at h
  simp only [map_add,map_pow,aeval_X,map_one] at h
  have tr := congrArg Matrix.trace (sub_eq_zero.mp h)
  have trB : B.trace = 0 := by
    change ((A G).map f).trace = 0
    rw [← AddMonoidHom.map_trace, G.trace_adjMatrix ℕ, map_zero]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have tr5 := ZMod.trace_pow_card (p := 5) B
  have tr25 := ZMod.trace_pow_card (p := 5) (B^5)
  rw [← pow_mul] at tr25
  have trU : U.trace = 52 := by simp [U,J,Matrix.trace,Matrix.diag]
  simp only [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, Fintype.card_fin,
    show 5*5=25 by decide,tr5,trB,zero_pow (by decide : 5≠0)] at tr25 tr
  rw [tr25,trU] at tr
  exact residue tr

/-- There are at most 51 vertices in maximum degree four and diameter three. -/
public theorem upper : DegreeDiameter.UpperBound 4 3 51 := by
  intro n G spec
  classical
  by_contra! h
  have bound := DegreeDiameterThreeIrreducible.upper_4_3 n G spec
  obtain rfl : n = 52 := by omega
  have deg (i : Fin 52) : G.degree i ≤ 4 := by
    refine le_trans (le_of_eq ?_) (spec.1 i)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have conn : G.Connected := ⟨fun u v => (spec.2 u v).choose.reachable⟩
  have diam (u v : Fin 52) : G.dist u v ≤ 3 := by
    obtain ⟨p,hp⟩ := spec.2 u v
    exact (dist_le p).trans hp
  have reg := DegreeDiameterDamerell.degree_eq conn deg diam (by decide)
  exact exclude G reg spec.2

end LeapsInBounds.Proofs.DegreeDiameterThreeDefectOne
