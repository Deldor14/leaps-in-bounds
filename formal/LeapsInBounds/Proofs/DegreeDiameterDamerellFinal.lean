module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# The last step of Damerell's proof

Let `q ≥ 2` and `k ≥ 3`, and let `λ` be a real, irrational algebraic integer with
`λ² < 4q`. Suppose that natural numbers `m` and `n > 0` satisfy
`m ((2k+1)λ² + (q-1)λ - 2(q+1)(kq+k+q)) = n (q+1) (λ² - 4q)`.
This is the multiplicity formula of Biggs, in the form Damerell evaluated it
(Steller, Theorem 5.6), for an eigenvalue `λ` of multiplicity `m` of a Moore graph
of degree `q + 1` and diameter `k` on `n` vertices; here it is a hypothesis, which
`DegreeDiameterDamerell` derives for each pair `(d, k)`.
Then `ρ = (λ² - 4q) / (λ - b)` with `b = 2(kq + q - k)` is rational, `λ` is a root
of `X² - ρX + (ρb - 4q)`, and this is the minimal polynomial of `λ` over `ℚ`.
As `λ` is an algebraic integer, `ρ` is an integer, but `0 < ρ < 1`.
-/

public section

namespace LeapsInBounds.Proofs.DegreeDiameterDamerell

open Polynomial

/-- An irrational algebraic integer that is a root of `X² - rX + c` with `r` and `c`
rational has `r` an integer. -/
lemma isInt_of_quadratic {l : ℝ} (hint : IsIntegral ℤ l)
    (hirr : l ∉ Set.range ((↑) : ℚ → ℝ)) {r c : ℚ} (hroot : l ^ 2 - r * l + c = 0) :
    ∃ z : ℤ, (z : ℚ) = r := by
  set p : ℚ[X] := X ^ 2 - C r * X + C c with hp
  have hdeg : p.natDegree = 2 := by rw [hp]; compute_degree!
  have hmonic : p.Monic := by
    rw [Monic, leadingCoeff, hdeg, hp]
    simp
  have haeval : aeval l p = 0 := by
    simp [hp, hroot]
  have hirred : Irreducible p := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; norm_num
    · intro s hs
      have hs' : s ^ 2 - r * s + c = 0 := by simpa [hp] using hs
      have hfac : (l - s) * (l - (r - s)) = 0 := by
        have : ((s ^ 2 - r * s + c : ℚ) : ℝ) = 0 := by rw [hs']; simp
        push_cast at this
        linear_combination hroot - this
      rcases mul_eq_zero.mp hfac with h | h
      · exact hirr ⟨s, by linarith⟩
      · exact hirr ⟨r - s, by push_cast; linarith⟩
  have hmin : minpoly ℚ l = p := (minpoly.eq_of_irreducible_of_monic hirred haeval hmonic).symm
  have hZ := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hcoeff : (minpoly ℚ l).coeff 1 = -r := by
    rw [hmin, hp]; simp [coeff_C]
  rw [hZ, coeff_map] at hcoeff
  have h1 : (((minpoly ℤ l).coeff 1 : ℤ) : ℚ) = -r := by simpa using hcoeff
  exact ⟨-(minpoly ℤ l).coeff 1, by push_cast; rw [h1]; ring⟩

/-- Damerell's contradiction. -/
theorem false_of_multiplicity {q k m n : ℕ} (hq : 2 ≤ q) (hk : 3 ≤ k) (hn : 0 < n) {l : ℝ}
    (hint : IsIntegral ℤ l) (hirr : l ∉ Set.range ((↑) : ℚ → ℝ)) (hl : l ^ 2 < 4 * q)
    (h : (m : ℝ) * ((2 * k + 1) * l ^ 2 + (q - 1) * l - 2 * (q + 1) * (k * q + k + q)) =
      n * (q + 1) * (l ^ 2 - 4 * q)) : False := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set b : ℝ := 2 * (k * q + q - k) with hb
  have hb6 : 8 * (q : ℝ) - 6 ≤ b := by rw [hb]; nlinarith
  have hlb : l < b := by nlinarith
  have hm : (m : ℝ) ≠ 0 := by
    rintro hm
    rw [hm, zero_mul] at h
    have : (n : ℝ) * (q + 1) * (l ^ 2 - 4 * q) < 0 := by
      apply mul_neg_of_pos_of_neg <;> nlinarith
    linarith
  -- `m (q-1) (l - b) = R (l² - 4q)`, with `R` an integer
  set R : ℚ := n * (q + 1) - (2 * k + 1) * m with hR
  have hkey : (m : ℝ) * (q - 1) * (l - b) = (R : ℝ) * (l ^ 2 - 4 * q) := by
    rw [hR, hb]; push_cast; linear_combination h
  have hlhs : (m : ℝ) * (q - 1) * (l - b) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero hm (by linarith)); linarith
  have hRne : (R : ℝ) ≠ 0 := by
    rintro hR0; rw [hR0, zero_mul] at hkey; exact hlhs hkey
  set r : ℚ := m * (q - 1) / R with hr
  have hrl : (r : ℝ) * (l - b) = l ^ 2 - 4 * q := by
    rw [hr]; push_cast
    field_simp
    linear_combination hkey
  -- `0 < r < 1`
  have hlb' : l - b < 0 := by linarith
  have hr0 : (0 : ℝ) < r := by
    by_contra hneg
    push Not at hneg
    have := mul_nonneg_of_nonpos_of_nonpos hneg hlb'.le
    linarith
  have hr1 : (r : ℝ) < 1 := by
    by_contra hge
    push Not at hge
    have hkq : (k : ℝ) * q - k - q ≥ 1 := by nlinarith
    have : (r : ℝ) * (l - b) ≤ 1 * (l - b) := mul_le_mul_of_nonpos_right hge hlb'.le
    nlinarith [sq_nonneg (l - 1 / 2)]
  obtain ⟨z, hz⟩ := isInt_of_quadratic hint hirr (r := r) (c := r * (2 * (k * q + q - k)) - 4 * q)
    (by push_cast; linear_combination -hrl)
  have hz0 : (0 : ℚ) < z := by rw [hz]; exact_mod_cast hr0
  have hz1 : (z : ℚ) < 1 := by rw [hz]; exact_mod_cast hr1
  have : (0 : ℤ) < z := by exact_mod_cast hz0
  have : z < (1 : ℤ) := by exact_mod_cast hz1
  omega

end LeapsInBounds.Proofs.DegreeDiameterDamerell
