module

public import LeapsInBounds.Proofs.DegreeDiameterThreeLargeDegree
import LeapsInBounds.Proofs.DegreeDiameterThreeDefectOne
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# The diameter-three defect-one obstruction

The rational spectrum settles degrees at least thirteen. Handshaking
settles odd degrees. For the remaining even degrees small prime fields
give identities whose traces contradict the first two walk moments.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterThreeAllDegrees

open Matrix SimpleGraph Finset Polynomial DegreeDiameterThreeTrace

/-- Each pair specifies a coefficient and an exponent. Each difference
has zero matrix trace by Frobenius, in every dimension. -/
private noncomputable def jumps (p : ℕ) : List (ℕ × ℕ) → (ZMod p)[X]
  | [] => 0
  | (c,i)::tail => c • (X^(i*p)-X^i) + jumps p tail

private lemma jumps_trace {p n : ℕ} (prime : Nat.Prime p)
    (B : Matrix (Fin n) (Fin n) (ZMod p)) (terms : List (ℕ × ℕ)) :
    (aeval B (jumps p terms)).trace = 0 := by
  have : Fact (Nat.Prime p) := ⟨prime⟩
  induction terms with
  | nil => simp [jumps]
  | cons pair tail ih =>
    rcases pair with ⟨c,i⟩
    simp only [jumps,map_add,map_nsmul,map_sub,map_pow,aeval_X,Matrix.trace_add,
      Matrix.trace_smul,Matrix.trace_sub,ih,add_zero,pow_mul,ZMod.trace_pow_card,
      ZMod.pow_card,sub_self,smul_zero]

private noncomputable def den (p r : ℕ) : (ZMod p)[X] :=
  (X-(r+1) • 1)*((walkPoly (ZMod p) r)^2-1)

private noncomputable def lhs (p r a b c j : ℕ) (terms : List (ℕ × ℕ)) : (ZMod p)[X] :=
  jumps p terms + a • 1 + b • X + c • X^2 + j • ((walkPoly (ZMod p) r)^2-1)

private theorem trace_test {n r p k : ℕ} (prime : Nat.Prime p) (a b c j : ℕ)
    (terms : List (ℕ × ℕ)) (divides : den p r ∣ lhs p r a b c j terms)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (reg : ∀ i, G.degree i = r+1)
    (identities : let B := (Nat.castRingHom (ZMod p)).mapMatrix (G.adjMatrix ℕ)
      aeval B ((walkPoly (ZMod p) r)^2-1) = k • ones (ZMod p) ∧ aeval B (den p r) = 0)
    (residue : a • (n : ZMod p) + c • ((n*(r+1) : ℕ) : ZMod p) +
      j • (k • (n : ZMod p)) ≠ 0) : False := by
  let f := Nat.castRingHom (ZMod p)
  let B := f.mapMatrix (G.adjMatrix ℕ)
  obtain ⟨square,ann⟩ := identities
  obtain ⟨q,hq⟩ := divides
  have h := congrArg (aeval B) hq
  rw [map_mul,show aeval B (den p r) = 0 from ann, zero_mul] at h
  simp only [lhs,map_add,map_nsmul,map_pow,map_one,aeval_X] at h
  rw [square] at h
  have tr := congrArg Matrix.trace h
  have trB : B.trace = 0 := by
    change ((G.adjMatrix ℕ).map f).trace = 0
    rw [← AddMonoidHom.map_trace, G.trace_adjMatrix ℕ, map_zero]
  have tr2 : (B^2).trace = ((n*(r+1) : ℕ) : ZMod p) := by
    have h2 : ((G.adjMatrix ℕ)^2).trace = n*(r+1) := by
      simp [Matrix.trace, Matrix.diag, pow_two, G.adjMatrix_mul_self_apply_self,reg]
    change (f.mapMatrix (G.adjMatrix ℕ)^2).trace = f (n*(r+1))
    rw [← map_pow, ← h2]
    exact (AddMonoidHom.map_trace f _).symm
  have trU := trace_ones (n := n) (ZMod p)
  simp only [Matrix.trace_add,Matrix.trace_one,Matrix.trace_smul,Fintype.card_fin,
    jumps_trace prime,trB,smul_zero,zero_add,add_zero,tr2,trU,Matrix.trace_zero] at tr
  exact residue tr

private theorem test {r p : ℕ} (hr : 2 ≤ r) (prime : Nat.Prime p) (a b c j : ℕ)
    (terms : List (ℕ × ℕ)) (divides : den p r ∣ lhs p r a b c j terms)
    (residue : let n : ℕ := (r+1)*(r^2+r+1)
      a • (n : ZMod p) + c • ((n*(r+1) : ℕ) : ZMod p) + j • ((n+2) • (n : ZMod p)) ≠ 0) :
    DegreeDiameter.UpperBound (r+1) 3 ((r+1)*(r^2+r+1)-1) := by
  apply upper_of_no_regular hr
  intro n _ G _ order reg diam
  exact trace_test prime a b c j terms divides G reg (equations G (ZMod p) order reg diam) (order ▸ residue)

/-- Dense coefficient lists, in ascending degree, keep the four polynomial
quotients small. Equality of polynomials is checked by normalization. -/
private noncomputable def dense (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | c::tail => (c : (ZMod p)[X]) + X * dense p tail

private lemma certificate_6 : den 5 5 ∣ lhs 5 5 4 2 0 3 [(3,1),(1,2),(1,4)] := by
  refine ⟨dense 5 [1,0,4,4,2,2,3,0,2,3,3,2,4,1],?_⟩
  have : CharP (ZMod 5)[X] 5 := inferInstance
  simp only [lhs,den,jumps,walkPoly,dense,nsmul_eq_mul]
  norm_num1
  ring_nf
  reduce_mod_char!
  ring_nf
  reduce_mod_char!

private lemma small_6 : DegreeDiameter.UpperBound 6 3 185 := by
  apply test (r := 5) (p := 5) (by decide) (by decide) 4 2 0 3 _ certificate_6
  dsimp only
  simp only [nsmul_eq_mul]
  decide

private lemma certificate_8 : den 5 7 ∣ lhs 5 7 0 2 3 4 [(4,1),(1,4)] := by
  refine ⟨dense 5 [2,2,1,1,2,2,0,3,3,3,3,4,1,1],?_⟩
  have : CharP (ZMod 5)[X] 5 := inferInstance
  simp only [lhs,den,jumps,walkPoly,dense,nsmul_eq_mul]
  norm_num1
  ring_nf
  reduce_mod_char!
  ring_nf
  reduce_mod_char!

private lemma small_8 : DegreeDiameter.UpperBound 8 3 455 := by
  apply test (r := 7) (p := 5) (by decide) (by decide) 0 2 3 4 _ certificate_8
  dsimp only
  simp only [nsmul_eq_mul]
  decide

private lemma small_10 : DegreeDiameter.UpperBound 10 3 909 := by
  apply test (r := 9) (p := 3) (by decide) (by decide) 1 1 1 1 [(1,1),(1,4)]
  · refine ⟨dense 3 [0,0,1,2,2,1],?_⟩
    have : CharP (ZMod 3)[X] 3 := inferInstance
    simp only [lhs,den,jumps,walkPoly,dense,nsmul_eq_mul]
    norm_num1
    ring_nf
    reduce_mod_char!
    ring_nf
    reduce_mod_char!
  · dsimp only
    simp only [nsmul_eq_mul]
    decide

private lemma small_12 : DegreeDiameter.UpperBound 12 3 1595 := by
  apply test (r := 11) (p := 17) (by decide) (by decide) 12 5 8 16 [(11,1),(1,2),(1,4)]
  · refine ⟨dense 17 [9,5,0,11,3,3,11] +
        X^7 * dense 17 [8,4,0,11,2,11,4] +
        X^14 * dense 17 [9,9,11,7,11,12,4] +
        X^21 * dense 17 [12,13,12,6,3,1,8] +
        X^28 * dense 17 [5,3,7,13,5,10,11] +
        X^35 * dense 17 [7,15,4,14,0,15,13] +
        X^42 * dense 17 [10,5,15,2,15,5,3] +
        X^49 * dense 17 [7,2,5,3,7,8,15] +
        X^56 * dense 17 [16,8,3,14,10,1],?_⟩
    have : CharP (ZMod 17)[X] 17 := inferInstance
    simp only [lhs,den,jumps,walkPoly,dense,nsmul_eq_mul]
    norm_num1
    ring_nf
    reduce_mod_char!
    ring_nf
    reduce_mod_char!
  · dsimp only
    simp only [nsmul_eq_mul]
    decide

private theorem odd_degree {r : ℕ} (hr : 2 ≤ r) (even : r % 2 = 0) :
    DegreeDiameter.UpperBound (r+1) 3 ((r+1)*(r^2+r+1)-1) := by
  apply upper_of_no_regular hr
  intro n _ G _ order reg diam
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [reg,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  have reduced := congrArg (· % 2) hs
  simp [order,Nat.mul_mod,Nat.add_mod,Nat.pow_mod,even] at reduced

/-- In every degree at least three, a diameter-three graph misses the Moore
bound by at least two vertices. -/
public theorem upper {r : ℕ} (hr : 2 ≤ r) :
    DegreeDiameter.UpperBound (r+1) 3 ((r+1)*(r^2+r+1)-1) := by
  by_cases high : 12 ≤ r
  · exact DegreeDiameterThreeLargeDegree.upper high
  by_cases even : r % 2 = 0
  · exact odd_degree hr even
  have cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by omega
  rcases cases with h | h | h | h | h <;> subst r
  · exact DegreeDiameterThreeDefectOne.upper
  · exact small_6
  · exact small_8
  · exact small_10
  · exact small_12

public theorem upper_twelve : DegreeDiameter.UpperBound 12 3 1595 := upper (r := 11) (by decide)

end LeapsInBounds.Proofs.DegreeDiameterThreeAllDegrees
