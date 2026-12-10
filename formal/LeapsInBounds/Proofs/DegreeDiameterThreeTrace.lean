module

public import LeapsInBounds.Proofs.DegreeDiameterThreeIrreducible
import all LeapsInBounds.Proofs.DegreeDiameterSmallDefect
public import LeapsInBounds.Proofs.DegreeDiameterFiveTwo
public import Mathlib.Algebra.Polynomial.AlgebraMap
import LeapsInBounds.Proofs.DegreeDiameterMooreGraph
public import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# The excess matrix at diameter three

In a regular graph, the entries of the short nonbacktracking walk
polynomial count paths with no immediate reversal. At defect one, the
excess is a symmetric permutation matrix. This yields a rank-one
identity and an annihilating polynomial over any commutative ring.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterThreeTrace

open Matrix Finset SimpleGraph Polynomial
private abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
@[expose] public def ones {n : ℕ} (R : Type) [One R] : Matrix (Fin n) (Fin n) R := .of fun _ _ => 1
public theorem trace_ones {n : ℕ} (R : Type) [Semiring R] : (ones (n := n) R).trace = n := by
  simp [ones,Matrix.trace,Matrix.diag]

variable {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
private abbrev A := G.adjMatrix ℕ

public theorem cover_entry (reg : ∀ i, G.degree i = r+1) (i j : Fin n)
    (near : ∃ p : G.Walk i j, p.length ≤ 3) :
    (2*r) * G.adjMatrix ℕ i j + r * (1 : Matrix (Fin n) (Fin n) ℕ) i j + 1 ≤
      (G.adjMatrix ℕ ^ 3) i j + (G.adjMatrix ℕ ^ 2) i j := by
  change (2*r) * A G i j + r * (1 : Mat n ℕ) i j + 1 ≤ (A G ^ 3) i j + (A G ^ 2) i j
  have sq (v : Fin n) : (A G ^ 2) v v = r+1 := by
    rw [pow_two, G.adjMatrix_mul_self_apply_self, reg]; rfl
  by_cases same : i = j
  · subst j
    simp [A, sq]
  simp only [Matrix.one_apply_ne same, mul_zero, add_zero]
  by_cases edge : G.Adj i j
  · have hj : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr edge
    have low (v : Fin n) (hv : v ∈ (G.neighborFinset i).erase j) :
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
    rw [aij,mul_one]
    omega
  · obtain ⟨p,hp⟩ := near
    have hw : 0 < (A G ^ p.length) i j := by
      rw [G.adjMatrix_pow_apply_eq_card_walk]; exact Fintype.card_pos_iff.mpr ⟨⟨p,rfl⟩⟩
    generalize hl : p.length = l at hp hw
    interval_cases l <;> simp_all [A, adjMatrix_apply] <;> omega

private def excess (r : ℕ) : Mat n ℕ := .of fun i j =>
  (A G ^ 3) i j + (A G ^ 2) i j - ((2*r) * A G i j + r * (1 : Mat n ℕ) i j + 1)

private lemma base (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 3) :
    A G ^ 3 + A G ^ 2 = (2*r) • A G + r • (1 : Mat n ℕ) + ones ℕ + excess G r := by
  ext i j
  exact (Nat.add_sub_of_le (cover_entry G reg i j (diam i j))).symm

private lemma symm_excess (r : ℕ) (i j : Fin n) : excess G r i j = excess G r j i := by
  have h := G.isSymm_adjMatrix (α := ℕ)
  simp only [excess,Matrix.of_apply,A]
  rw [h.apply i j, (h.pow 3).apply i j, (h.pow 2).apply i j]
  by_cases same : i = j
  · subst j; rfl
  · simp [same,Ne.symm same]

private lemma row_excess (order : n = (r+1)*(r^2+r+1)) (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 3) (i : Fin n) :
    ∑ j, excess G r i j = 1 := by
  have rows := DegreeDiameterFiveTwo.row_count G (r := r) reg
  have r1 : ∑ j, A G i j = r+1 := by simpa using rows 1 i
  have h := congrArg (fun M : Mat n ℕ => ∑ j, M i j) (base G reg diam)
  simp only [Matrix.add_apply, Finset.sum_add_distrib] at h
  change _ = (∑ j, (2*r) * A G i j) + (∑ j, r * (1 : Mat n ℕ) i j) + _ + _ at h
  simp only [← Finset.mul_sum] at h
  rw [rows 3 i, rows 2 i, r1] at h
  simp [ones,Matrix.one_apply] at h
  nlinarith only [h,order]

@[expose] public noncomputable def walkPoly (R : Type) [CommRing R] (r : ℕ) : R[X] :=
  X^3 + X^2 - (2*r) • X - r • 1

/-- A symmetric natural matrix with row sums one acts as an involution
and fixes the all-ones matrix on either side. -/
public theorem permutation (R : Type) [CommRing R] (M : Matrix (Fin n) (Fin n) ℕ)
    (sym : ∀ i j, M i j = M j i) (rows : ∀ i, ∑ j, M i j = 1) :
    let Q := (Nat.castRingHom R).mapMatrix M
    Q^2 = 1 ∧ Q * ones R = ones R ∧ ones R * Q = ones R := by
  let f := Nat.castRingHom R
  let Q := f.mapMatrix M
  let U := ones (n := n) R
  have mapJ : f.mapMatrix (ones ℕ) = U := by ext i j; exact f.map_one
  have Q2 : Q^2 = 1 := by
    have h := DegreeDiameterSmallDefect.matching M sym
      (e := 1) (by decide) rows
    change (f.mapMatrix M)^2 = 1
    rw [← map_pow, h,one_smul,map_one]
  have QU : Q * U = U := by
    have h : M * ones ℕ = ones ℕ := by
      ext i j; simpa [Matrix.mul_apply, ones] using rows i
    simpa only [map_mul,mapJ] using congrArg f.mapMatrix h
  have UQ : U * Q = U := by
    have h : ones ℕ * M = ones ℕ := by
      ext i j
      simp only [Matrix.mul_apply, ones, Matrix.of_apply,one_mul]
      exact (sum_congr rfl fun k _ => sym k j).trans (rows j)
    simpa only [map_mul,mapJ] using congrArg f.mapMatrix h
  exact ⟨Q2,QU,UQ⟩

/-- At defect one, the square of the walk polynomial differs from the identity
by a multiple of the all-ones matrix. The adjacency matrix annihilates this
term after subtracting its row degree. -/
public theorem equations (R : Type) [CommRing R] (order : n = (r+1)*(r^2+r+1)) (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ i j, ∃ w : G.Walk i j, w.length ≤ 3) :
    let B := (Nat.castRingHom R).mapMatrix (G.adjMatrix ℕ)
    aeval B ((walkPoly R r)^2-1) = (n+2) • ones R ∧
    aeval B ((X-(r+1) • 1)*((walkPoly R r)^2-1)) = 0 := by
  let f := Nat.castRingHom R
  let B := f.mapMatrix (A G)
  let Q := f.mapMatrix (excess G r)
  let U := ones (n := n) R
  have mapJ : f.mapMatrix (ones ℕ) = U := by ext i j; exact f.map_one
  have BQ : aeval B (walkPoly R r) = U + Q := by
    have h := congrArg f.mapMatrix (base G reg diam)
    simp only [map_add, map_nsmul, map_one, map_pow, mapJ] at h
    change B^3 + B^2 = (2*r) • B + r • (1 : Mat n R) + U + Q at h
    simp only [walkPoly,map_sub,map_add,map_pow,aeval_X,map_nsmul,map_one]
    rw [h]
    abel
  obtain ⟨Q2,QU,UQ⟩ := permutation R (excess G r) (symm_excess G r) (row_excess G order reg diam)
  have U2 : U*U = n • U := by
    ext i j
    simp [U,ones,Matrix.mul_apply]
  have BU : B*U = (r+1) • U := by
    have h : A G * ones ℕ = (r+1) • ones ℕ := by ext i j; simp [A,ones,reg]
    simpa only [map_mul,map_nsmul,mapJ] using congrArg f.mapMatrix h
  have square : aeval B ((walkPoly R r)^2-1) = (n+2) • U := by
    rw [map_sub,map_pow,map_one,BQ,pow_two,add_mul,mul_add,mul_add,U2,UQ,QU,
      ← pow_two,Q2]
    simp only [succ_nsmul]
    abel
  have ann : aeval B ((X-(r+1) • 1)*((walkPoly R r)^2-1)) = 0 := by
    rw [map_mul,map_sub,aeval_X,map_nsmul,map_one,square,sub_mul,Matrix.mul_smul,BU,
      Matrix.mul_smul]
    rw [Matrix.smul_mul,one_mul,sub_self]
  exact ⟨square,ann⟩

/-- To improve the Moore obstruction by one more vertex it suffices to
exclude a regular graph of the defect-one order. -/
public theorem upper_of_no_regular {r : ℕ} (hr : 2 ≤ r)
    (exclude : ∀ (n : ℕ) [Nonempty (Fin n)] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n = (r+1)*(r^2+r+1) → (∀ i, G.degree i = r+1) →
      (∀ i j, ∃ w : G.Walk i j, w.length ≤ 3) → False) :
    DegreeDiameter.UpperBound (r+1) 3 ((r+1)*(r^2+r+1)-1) := by
  intro n G spec
  classical
  by_contra! h
  have bound := DegreeDiameterThreeIrreducible.upper (d := r+1) (by omega) n G spec
  simp [sum_range_succ] at bound
  have order : n = (r+1)*(r^2+r+1) := by
    have eq : (r+1)*(1+r+r^2) = (r+1)*(r^2+r+1) := by ring
    omega
  have hn : 0 < n := by rw [order]; positivity
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have deg (i : Fin n) : G.degree i ≤ r+1 := by
    refine le_trans (le_of_eq ?_) (spec.1 i)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have conn : G.Connected := ⟨fun u v => (spec.2 u v).choose.reachable⟩
  have diam (u v : Fin n) : G.dist u v ≤ 3 := by
    obtain ⟨w,hw⟩ := spec.2 u v
    exact (dist_le w).trans hw
  have reg := DegreeDiameterDamerell.degree_eq conn deg diam (by
    simp [order,sum_range_succ]; nlinarith)
  exact exclude n G order reg spec.2

/-- A cubic Frobenius trace test for a proposed defect-one order. The
divisibility can be checked in the small polynomial ring over the prime field. -/
public theorem upper_of_trace {r p : ℕ} (hr : 2 ≤ r) (prime : Nat.Prime p) (c : ℕ)
    (divides : (X-(r+1) • 1)*((walkPoly (ZMod p) r)^2-1) ∣
      X^(p*p)+X^p+X+1 - c • ((walkPoly (ZMod p) r)^2-1))
    (residue : let n : ℕ := (r+1)*(r^2+r+1)
      (n : ZMod p) ≠ c • ((n+2) • (n : ZMod p))) :
    DegreeDiameter.UpperBound (r+1) 3 ((r+1)*(r^2+r+1)-1) := by
  apply upper_of_no_regular hr
  intro n _ G _ order reg diam
  let f := Nat.castRingHom (ZMod p)
  let B := f.mapMatrix (G.adjMatrix ℕ)
  obtain ⟨square,ann⟩ := equations G (ZMod p) order reg diam
  obtain ⟨q,hq⟩ := divides
  have h := congrArg (aeval B) hq
  rw [map_mul,ann,zero_mul,map_sub,map_nsmul,square] at h
  simp only [map_add,map_pow,aeval_X,map_one] at h
  have tr := congrArg Matrix.trace (sub_eq_zero.mp h)
  have trB : B.trace = 0 := by
    change ((G.adjMatrix ℕ).map f).trace = 0
    rw [← AddMonoidHom.map_trace, G.trace_adjMatrix ℕ, map_zero]
  have : Fact (Nat.Prime p) := ⟨prime⟩
  have trp := ZMod.trace_pow_card (p := p) B
  have trpp := ZMod.trace_pow_card (p := p) (B^p)
  rw [← pow_mul] at trpp
  have trU : (ones (n := n) (ZMod p)).trace = n := by simp [ones,Matrix.trace,Matrix.diag]
  simp only [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, Fintype.card_fin,
    trpp,trp,trB,zero_pow prime.ne_zero,zero_add,trU] at tr
  exact residue (order ▸ tr)

end LeapsInBounds.Proofs.DegreeDiameterThreeTrace
