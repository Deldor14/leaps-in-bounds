module

public import LeapsInBounds.Proofs.BookRamseyGen.ModTraceAlg
public import LeapsInBounds.Proofs.BookRamseyGen.ModTracePoly
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Book Ramsey cells: the trace obstruction from certificates

Let `B` be a square rational matrix with `det B = 0`, annihilated by `X * ∏ g` for a list of monic integer
polynomials `g`. Assume that the characteristic polynomial of `B` splits over `ℝ` and that every real root `θ`
has `θ ^ 2 ≤ β`. Assume that every `g` has a certificate (`GoodCert`): an odd prime `p` with `g` dividing a power
of `X ^ p ^ r + X` modulo `p`, where `p = q` or `p ^ 2` exceeds `(n - 1) ^ 2 β`. Then `q` divides the trace of `B`
(`trace_of_certs`).

Proof. Write the characteristic polynomial as `X * χ₁`. The polynomial `χ₁` splits into monic factors `c`, one
for `X` and one for every `g`, each dividing a power of its factor (`exists_factors`). The trace is minus the sum
of the next coefficients. Every next coefficient is an integer multiple of its prime `p` (`nextCoeff_of_cert`) and
is at most `(n - 1) √β` in absolute value (`abs_nextCoeff_le`), so it is zero when `p ≠ q`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen.ModTrace
open Polynomial

/-- A monic divisor `c` of a real-rooted polynomial whose roots `θ` have `θ ^ 2 ≤ β` has next coefficient at
most `deg c * √β` in absolute value. -/
theorem abs_nextCoeff_le {c χ : ℚ[X]} (hc : c.Monic) (hχ : χ ≠ 0) (hdvd : c ∣ χ)
    (hsplit : (χ.map (algebraMap ℚ ℝ)).Splits) {β : ℝ}
    (hroot : ∀ θ : ℝ, (χ.map (algebraMap ℚ ℝ)).IsRoot θ → θ ^ 2 ≤ β) :
    |((c.nextCoeff : ℚ) : ℝ)| ≤ c.natDegree * √β := by
  have hinj : Function.Injective (algebraMap ℚ ℝ) := (algebraMap ℚ ℝ).injective
  have hχ' : χ.map (algebraMap ℚ ℝ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hχ
  have hd' : c.map (algebraMap ℚ ℝ) ∣ χ.map (algebraMap ℚ ℝ) := Polynomial.map_dvd _ hdvd
  have hs : (c.map (algebraMap ℚ ℝ)).Splits := hsplit.of_dvd hχ' hd'
  have h1 : ((c.nextCoeff : ℚ) : ℝ) = -(c.map (algebraMap ℚ ℝ)).roots.sum := by
    rw [← hs.nextCoeff_eq_neg_sum_roots_of_monic (hc.map _), nextCoeff_map hinj]
    rfl
  have hle : ∀ x ∈ (c.map (algebraMap ℚ ℝ)).roots.map abs, x ≤ √β := by
    intro x hx
    obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.mp hx
    exact Real.abs_le_sqrt (hroot θ ((isRoot_of_mem_roots hθ).dvd hd'))
  rw [h1, abs_neg]
  calc |(c.map (algebraMap ℚ ℝ)).roots.sum|
      ≤ ((c.map (algebraMap ℚ ℝ)).roots.map abs).sum := Multiset.abs_sum_le_sum_abs
    _ ≤ ((c.map (algebraMap ℚ ℝ)).roots.map abs).card • √β := Multiset.sum_le_card_nsmul _ _ hle
    _ = c.natDegree * √β := by
      rw [Multiset.card_map, ← hs.natDegree_eq_card_roots, natDegree_map_eq_of_injective hinj, nsmul_eq_mul]

/-- **Trace obstruction from certificates.** -/
theorem trace_of_certs {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℚ) (gs : List ℤ[X])
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {Bd : ℤ} {β : ℝ}
    (hann : aeval B ((X * gs.prod).map (Int.castRingHom ℚ)) = 0) (hdet : B.det = 0)
    (hsplit : (B.charpoly.map (algebraMap ℚ ℝ)).Splits)
    (hroot : ∀ θ : ℝ, (B.charpoly.map (algebraMap ℚ ℝ)).IsRoot θ → θ ^ 2 ≤ β)
    (hbound : ((Fintype.card n : ℝ) - 1) ^ 2 * β ≤ Bd)
    (hgood : ∀ g ∈ gs, GoodCert Bd q g) : ∃ z : ℤ, B.trace = (q : ℚ) * z := by
  classical
  -- the characteristic polynomial is `X * χ₁`
  have hX : (X : ℚ[X]) ∣ B.charpoly := by
    have h0 : B.charpoly.IsRoot 0 := by
      rw [IsRoot, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, hdet, mul_zero]
    simpa using dvd_iff_isRoot.mpr h0
  obtain ⟨χ₁, hχ₁⟩ := hX
  have hm1 : χ₁.Monic := monic_X.of_mul_monic_left (hχ₁ ▸ B.charpoly_monic)
  have hdeg : χ₁.natDegree + 1 = Fintype.card n := by
    have h := Matrix.charpoly_natDegree_eq_dim B
    rw [hχ₁, monic_X.natDegree_mul hm1, natDegree_X] at h
    omega
  have hgoodX : ∀ g ∈ X :: gs, GoodCert Bd q g := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · refine ⟨monic_X, q, 1, 1, hq, hq2, Or.inl rfl, ?_⟩
      rw [Polynomial.map_X, pow_one, pow_one]
      exact dvd_add (dvd_pow_self X hq.ne_zero) dvd_rfl
    · exact hgood g hg
  -- `χ₁` divides a power of the product
  have hprod : ((X :: gs).map (Polynomial.map (Int.castRingHom ℚ))).prod =
      (X * gs.prod).map (algebraMap ℤ ℚ) := by
    rw [← List.prod_cons, Polynomial.map_list_prod]
    rfl
  have hdvd : χ₁ ∣ ((X :: gs).map (Polynomial.map (Int.castRingHom ℚ))).prod ^ Fintype.card n := by
    rw [hprod]
    exact (Dvd.intro_left _ hχ₁.symm).trans (charpoly_dvd_pow B _ hann)
  obtain ⟨cs, hcs, hcprod⟩ := exists_factors _ _ χ₁ hm1 hdvd
  have hcsdvd : ∀ c ∈ cs, c ∣ B.charpoly ∧ c.natDegree + 1 ≤ Fintype.card n := by
    intro c hc
    have h1 : c ∣ χ₁ := hcprod ▸ List.dvd_prod hc
    refine ⟨h1.trans (Dvd.intro_left _ hχ₁.symm), ?_⟩
    have := natDegree_le_of_dvd h1 hm1.ne_zero
    omega
  -- every factor has next coefficient `q * z`
  have key : ∀ (gl : List ℤ[X]) (cs : List ℚ[X]),
      List.Forall₂ (fun c h => c.Monic ∧ c ∣ h ^ Fintype.card n) cs
        (gl.map (Polynomial.map (Int.castRingHom ℚ))) →
      (∀ g ∈ gl, GoodCert Bd q g) → (∀ c ∈ cs, c ∣ B.charpoly ∧ c.natDegree + 1 ≤ Fintype.card n) →
      cs.prod.Monic ∧ ∃ z : ℤ, cs.prod.nextCoeff = (q : ℚ) * z := by
    intro gl
    induction gl with
    | nil =>
      intro cs h _ _
      rw [List.map_nil, List.forall₂_nil_right_iff] at h
      subst h
      refine ⟨by simp, 0, ?_⟩
      rw [List.prod_nil, ← C_1, nextCoeff_C_eq_zero]
      simp
    | cons g gl ih =>
      intro cs h hg hc
      rw [List.map_cons, List.forall₂_cons_right_iff] at h
      obtain ⟨c, cs', ⟨hcm, hcd⟩, hrest, rfl⟩ := h
      obtain ⟨hrm, z₂, hz₂⟩ := ih cs' hrest (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
        (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))
      obtain ⟨hgm, p, r, k, hp, hp2, hcase, hcert⟩ := hg g List.mem_cons_self
      have := Fact.mk hp
      obtain ⟨z, hz⟩ := nextCoeff_of_cert hcm hgm hcd hp2 hcert
      have hz1 : ∃ z₁ : ℤ, c.nextCoeff = (q : ℚ) * z₁ := by
        rcases hcase with rfl | hbig
        · exact ⟨z, hz⟩
        · obtain ⟨hcχ, hcdeg⟩ := hc c List.mem_cons_self
          have hb := abs_nextCoeff_le hcm B.charpoly_monic.ne_zero hcχ hsplit hroot
          have hdegR : (c.natDegree : ℝ) ≤ (Fintype.card n : ℝ) - 1 := by
            have : (c.natDegree : ℝ) + 1 ≤ Fintype.card n := by exact_mod_cast hcdeg
            linarith
          have hlt : ((Fintype.card n : ℝ) - 1) * √β < p := by
            rcases le_or_gt 0 β with hβ | hβ
            · have h1 : (((Fintype.card n : ℝ) - 1) * √β) ^ 2 < (p : ℝ) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hβ]
                calc ((Fintype.card n : ℝ) - 1) ^ 2 * β ≤ (Bd : ℝ) := hbound
                  _ < (p : ℝ) ^ 2 := by exact_mod_cast hbig
              exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg p) h1
            · rw [Real.sqrt_eq_zero_of_nonpos hβ.le, mul_zero]
              exact_mod_cast hp.pos
          have hzR : ((c.nextCoeff : ℚ) : ℝ) = (p : ℝ) * (z : ℝ) := by
            rw [hz]
            push_cast
            ring
          have hz0 : z = 0 := by
            by_contra hne
            have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
            have h2 : (p : ℝ) ≤ |((c.nextCoeff : ℚ) : ℝ)| := by
              rw [hzR, abs_mul, Nat.abs_cast]
              nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
            have h3 : (c.natDegree : ℝ) * √β ≤ ((Fintype.card n : ℝ) - 1) * √β :=
              mul_le_mul_of_nonneg_right hdegR (Real.sqrt_nonneg β)
            linarith
          exact ⟨0, by rw [hz, hz0]; simp⟩
      obtain ⟨z₁, hz₁⟩ := hz1
      refine ⟨by rw [List.prod_cons]; exact hcm.mul hrm, z₁ + z₂, ?_⟩
      rw [List.prod_cons, hcm.nextCoeff_mul hrm, hz₁, hz₂]
      push_cast
      ring
  obtain ⟨-, z, hz⟩ := key (X :: gs) cs hcs hgoodX hcsdvd
  have hX0 : (X : ℚ[X]).nextCoeff = 0 := by
    rw [← sub_zero (X : ℚ[X]), ← C_0, nextCoeff_X_sub_C, neg_zero]
  refine ⟨-z, ?_⟩
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, hχ₁, monic_X.nextCoeff_mul hm1, hX0, zero_add, hcprod, hz]
  push_cast
  ring

end LeapsInBounds.Proofs.BookRamseyGen.ModTrace
