module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic

/-! Rational traces from irreducible factors of an annihilating polynomial. -/

public section
namespace LeapsInBounds.Proofs.CageRationalSpectrum

open Polynomial Matrix

private theorem right_factor {R : Type*} [Ring R] (p : R[X]) (a : R) :
    ∃ b, p - C (p.eval a) = b * (X - C a) := by
  induction p using Polynomial.induction_on with
  | C r => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨s+t, by rw [eval_add, map_add, add_mul, ← hs, ← ht]; abel⟩
  | monomial n r ih =>
    let p : R[X] := C r * X^n
    obtain ⟨s, hs⟩ := ih
    change p - C (p.eval a) = _ at hs
    rw [pow_succ, ← mul_assoc]
    refine ⟨X*s + C (p.eval a), ?_⟩
    change p*X - C ((p*X).eval a) = _
    calc
      _ = X * (p - C (p.eval a)) + C (p.eval a) * (X - C a) := by
        rw [eval_mul_X, map_mul, mul_sub, mul_sub, X_mul, X_mul]; abel
      _ = _ := by rw [hs, add_mul, mul_assoc]

/-- Every annihilating polynomial of a matrix has all the irreducible
factors of its characteristic polynomial, with multiplicity bounded
after taking the dimension-th power. -/
theorem charpoly_dvd_power {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (p : K[X]) (h : aeval A p = 0) :
    A.charpoly ∣ p ^ n := by
  let T := matPolyEquiv (n := Fin n) (R := K)
  let P := T (p • (1 : Matrix (Fin n) (Fin n) K[X]))
  have root : P.eval A = 0 := by
    simpa only [P, T, matPolyEquiv_smul_one, eval_map, aeval_def] using h
  obtain ⟨b, hb⟩ := right_factor P A
  rw [root, map_zero, sub_zero, ← matPolyEquiv_charmatrix A] at hb
  have fact : p • (1 : Matrix (Fin n) (Fin n) K[X]) = T.symm b * A.charmatrix := by
    apply T.injective
    simpa only [map_mul, AlgEquiv.apply_symm_apply, P] using hb
  refine ⟨(T.symm b).det, ?_⟩
  simpa [det_smul, det_mul, charpoly, mul_comm] using congrArg det fact

/-- If a rational matrix is annihilated by two monic irreducible factors,
the characteristic polynomial consists of powers of those factors. -/
theorem two_factors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (p q : ℚ[X])
    (pm : p.Monic) (qm : q.Monic) (pi : Irreducible p) (qi : Irreducible q)
    (ann : aeval A (p*q) = 0) : ∃ i j : ℕ, A.charpoly = p ^ i * q ^ j := by
  have dvd := charpoly_dvd_power A _ ann
  rw [mul_pow] at dvd
  obtain ⟨s,t,hs,ht,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨i,-,si⟩ := (dvd_prime_pow pi.prime n).mp hs
  obtain ⟨j,-,tj⟩ := (dvd_prime_pow qi.prime n).mp ht
  refine ⟨i,j,eq_of_monic_of_associated A.charpoly_monic ((pm.pow _).mul (qm.pow _)) ?_⟩
  rw [eq]
  exact si.mul_mul tj

/-- Degree and trace as an integer combination of the two monic factors. -/
theorem degree_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (p q : ℚ[X])
    (pm : p.Monic) (qm : q.Monic) (pi : Irreducible p) (qi : Irreducible q)
    (ann : aeval A (p*q) = 0) :
    ∃ i j : ℕ, n = i*p.natDegree + j*q.natDegree ∧
      A.trace = -((i : ℚ)*p.nextCoeff + (j : ℚ)*q.nextCoeff) := by
  obtain ⟨i,j,h⟩ := two_factors A p q pm qm pi qi ann
  refine ⟨i,j,?_,?_⟩
  · have := congrArg natDegree h
    simpa [natDegree_mul (pow_ne_zero _ pm.ne_zero)
      (pow_ne_zero _ qm.ne_zero), natDegree_pow] using this
  · rw [trace_eq_neg_charpoly_nextCoeff, h, (pm.pow i).nextCoeff_mul (qm.pow j),
        pm.nextCoeff_pow, qm.nextCoeff_pow, nsmul_eq_mul, nsmul_eq_mul]

end LeapsInBounds.Proofs.CageRationalSpectrum
