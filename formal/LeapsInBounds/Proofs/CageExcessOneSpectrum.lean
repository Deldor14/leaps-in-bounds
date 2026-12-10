module

public import LeapsInBounds.Proofs.DegreeDiameterDamerellSpectral
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! A trace test for the two eigenspaces of the antipodal involution
in a regular graph of girth five and excess one. -/

public section
namespace LeapsInBounds.Proofs.CageExcessOneSpectrum

open Matrix Polynomial Finset

/-- In the spectrum of a real symmetric matrix satisfying `B³ = q B`,
every nonzero eigenvalue is a signed square root of `q`. A nonzero
rational trace therefore forces the natural number `q` to be a square. -/
theorem square_of_cubic {n q : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (cube : B ^ 3 = (q : ℝ) • B)
    {t : ℚ} (ht : B.trace = (t : ℝ)) (hne : t ≠ 0) : IsSquare q := by
  let p : ℝ[X] := X ^ 3 - C (q : ℝ) * X
  have ann : aeval B p = 0 := by
    simp [p, cube, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have signed (i : Fin n) : ∃ z : ℤ, hB.eigenvalues i = (z : ℝ) * Real.sqrt q := by
    have root := DegreeDiameterDamerell.eval_eigenvalue_eq_zero hB ann i
    simp [p] at root
    have prod : hB.eigenvalues i * (hB.eigenvalues i - Real.sqrt q) *
        (hB.eigenvalues i + Real.sqrt q) = 0 := by
      linear_combination root - hB.eigenvalues i * Real.sq_sqrt (Nat.cast_nonneg q)
    rcases mul_eq_zero.mp prod with ha | hb
    · rcases mul_eq_zero.mp ha with hz | hp
      · exact ⟨0, by simpa using hz⟩
      · exact ⟨1, by simpa using sub_eq_zero.mp hp⟩
    · exact ⟨-1, by push_cast; linarith⟩
  choose z hz using signed
  have sum : B.trace = ((∑ i, z i : ℤ) : ℝ) * Real.sqrt q := by
    rw [hB.trace_eq_sum_eigenvalues]
    simp [hz, Finset.sum_mul]
  have nz : (∑ i, z i) ≠ 0 := by
    intro h
    rw [h] at sum
    exact hne (by exact_mod_cast (show (t : ℝ) = 0 by simpa [ht] using sum))
  by_contra hn
  apply (irrational_sqrt_natCast_iff.mpr hn)
  refine ⟨t / (∑ i, z i : ℤ), ?_⟩
  push_cast
  apply (div_eq_iff (by exact_mod_cast nz)).mpr
  simpa [ht, mul_comm] using sum

/-- Apply the trace test on the range of a commuting symmetric projector. -/
theorem square_on_projector {n q : ℕ} {S P : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (hP : P.IsHermitian) (comm : Commute S P)
    (idem : P ^ 2 = P) (quad : S ^ 2 * P = (q : ℝ) • P)
    {t : ℚ} (ht : (S * P).trace = (t : ℝ)) (hne : t ≠ 0) : IsSquare q := by
  have sym : (S * P).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, hP.eq, hS.eq, comm.eq]
  have sq : (S * P) ^ 2 = (q : ℝ) • P := by rw [comm.mul_pow, idem, quad]
  apply square_of_cubic sym _ ht hne
  rw [pow_succ', sq, Matrix.mul_smul, Matrix.mul_assoc, ← pow_two, idem]

/-- The two antipodal subspaces force two integer squares. In the fixed
subspace we first subtract the projection `R` onto constant vectors. -/
theorem square_tests {n d : ℕ} (hd : 3 ≤ d) (hn : 0 < n)
    {S Q R : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (sq : S * Q = Q * S) (sr : S * R = R * S) (qq : Q * Q = 1)
    (qr : Q * R = R) (rq : R * Q = R) (rr : R * R = R)
    (s2 : S ^ 2 = (4 * (d : ℝ) - 3) • 1 + (4 * (n : ℝ)) • R - (4 : ℝ) • Q)
    (ts : S.trace = n) (tsq : (S * Q).trace = 0)
    (tsr : (S * R).trace = 2 * (d : ℝ) + 1) :
    IsSquare (4 * d + 1) ∧ (n ≠ 4 * d + 2 → IsSquare (4 * d - 7)) := by
  let M := (1 / 2 : ℝ) • (1 - Q)
  let P := (1 / 2 : ℝ) • (1 + Q) - R
  have hm : M.IsHermitian := (isHermitian_one.sub hQ).smul (by simp [IsSelfAdjoint])
  have hp : P.IsHermitian :=
    ((isHermitian_one.add hQ).smul (by simp [IsSelfAdjoint])).sub hR
  have cm : Commute S M := by
    change S * M = M * S
    simp [M, mul_sub, sub_mul, sq]
  have cp : Commute S P := by
    change S * P = P * S
    simp [P, mul_sub, sub_mul, mul_add, add_mul, sq, sr]
  have qm : Q * M = -M := by
    simp only [M, Matrix.mul_smul, mul_sub, mul_one, qq]; module
  have rm : R * M = 0 := by simp [M, mul_sub, rq]
  have qp : Q * P = P := by
    simp only [P, mul_sub, Matrix.mul_smul, mul_add, mul_one, qq, qr]; module
  have rp : R * P = 0 := by
    simp only [P, mul_sub, Matrix.mul_smul, mul_add, mul_one, rr, rq]; module
  have mm : M ^ 2 = M := by
    rw [pow_two]; conv_lhs => lhs; unfold M
    rw [Matrix.smul_mul, sub_mul, one_mul, qm]; module
  have pp : P ^ 2 = P := by
    rw [pow_two]; conv_lhs => lhs; unfold P
    rw [sub_mul, Matrix.smul_mul, add_mul, one_mul, qp, rp]; module
  constructor
  · apply square_on_projector hS hm cm mm (t := (n : ℚ) / 2)
    · rw [s2, sub_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          one_mul, rm, qm]; push_cast; module
    · simp [M, mul_sub, ts, tsq, Matrix.trace_sub, Matrix.trace_smul]
      ring
    · positivity
  · intro hn'
    apply square_on_projector hS hp cp pp (t := (n : ℚ) / 2 - (2 * d + 1))
    · rw [s2, sub_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          one_mul, rp, qp, Nat.cast_sub (by omega : 7 ≤ 4 * d)]; push_cast; module
    · simp [P, mul_sub, mul_add, ts, tsq, tsr, Matrix.trace_smul,
            Matrix.trace_sub, Matrix.trace_add]
      ring
    · intro h
      apply hn'
      exact_mod_cast (show (n : ℚ) = 4 * d + 2 by linarith)

/-- Two odd squares differing by eight must be one and nine. -/
theorem incompatible {d : ℕ} (hd : 3 ≤ d) (hi : IsSquare (4 * d + 1))
    (lo : d ≠ 4 → IsSquare (4 * d - 7)) : False := by
  by_cases four : d = 4
  · subst d
    obtain ⟨u, hu⟩ := hi
    by_cases h : u ≤ 4
    · have := Nat.mul_self_le_mul_self h; omega
    · have := Nat.mul_self_le_mul_self (show 5 ≤ u by omega); omega
  obtain ⟨u, hu⟩ := hi
  obtain ⟨v, hv⟩ := lo four
  have diff : u * u = v * v + 8 := by omega
  have hv' : 3 ≤ v := by
    by_contra! h
    interval_cases v <;> omega
  have lt : v < u := by
    by_contra! h; have := Nat.mul_self_le_mul_self h; omega
  by_cases next : u = v + 1
  · subst u; have : 2 * v + 1 = 8 := by nlinarith
    omega
  · have hh : v + 2 ≤ u := by omega
    have := Nat.mul_self_le_mul_self hh
    nlinarith

end LeapsInBounds.Proofs.CageExcessOneSpectrum
