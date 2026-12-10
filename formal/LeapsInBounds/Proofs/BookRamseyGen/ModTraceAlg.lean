module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

/-!
# Book Ramsey cells: the trace of an annihilated block, modulo a prime

Let `B` be a square rational matrix annihilated by a monic integer polynomial `h`. Its characteristic polynomial
divides a power of `h` (`charpoly_dvd_pow`). By Gauss's lemma every monic rational divisor `c` of a power of `h`
has integer coefficients and divides the same power of `h` in `ℤ[X]`.

If `p` is an odd prime and `h` divides a power of `X ^ p ^ r + X` modulo `p`, then every root `a` of `c` modulo `p`
satisfies `a ^ p ^ r = -a`. The sum `s` of the roots lies in the prime field, so `s ^ p ^ r = s`; it also equals
`-s`. Hence `s = 0` and `p` divides the next coefficient of `c` (`nextCoeff_of_cert`); in particular `p` divides
the trace of `B` (`trace_dvd_of_cert`).

A monic polynomial that divides a power of a product splits into monic factors along the product
(`exists_factors`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen.ModTrace
open Polynomial

/-- Over `ZMod p` with `p` odd: a monic divisor of a power of `X ^ p ^ r + X` has next coefficient zero. -/
theorem nextCoeff_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {q : (ZMod p)[X]} (hq : q.Monic)
    {r e : ℕ} (hdvd : q ∣ (X ^ p ^ r + X) ^ e) : q.nextCoeff = 0 := by
  let K := AlgebraicClosure (ZMod p)
  let i : ZMod p →+* K := algebraMap (ZMod p) K
  have hinj : Function.Injective i := (algebraMap (ZMod p) K).injective
  have hsplit : (q.map i).Splits := IsAlgClosed.splits _
  have hsum : (q.map i).nextCoeff = -(q.map i).roots.sum :=
    hsplit.nextCoeff_eq_neg_sum_roots_of_monic (hq.map i)
  have hroot : ∀ a ∈ (q.map i).roots, a ^ p ^ r = -a := by
    intro a ha
    have h0 : (q.map i).IsRoot a := isRoot_of_mem_roots ha
    have hd : q.map i ∣ (X ^ p ^ r + X) ^ e := by
      have := Polynomial.map_dvd i hdvd
      simpa using this
    have h1 : (a ^ p ^ r + a) ^ e = 0 := by
      have := h0.dvd hd
      simpa [IsRoot] using this
    have h2 : a ^ p ^ r + a = 0 := by
      by_contra hne
      exact pow_ne_zero e hne h1
    exact eq_neg_of_add_eq_zero_left h2
  set s := (q.map i).roots.sum with hs
  have h1 : s ^ p ^ r = -s := by
    rw [hs, multiset_sum_pow_char_pow, Multiset.map_congr rfl hroot, Multiset.sum_map_neg']
  have h2 : s ^ p ^ r = s := by
    have e1 : s = i (-q.nextCoeff) := by
      rw [map_neg, ← nextCoeff_map hinj, hsum, neg_neg]
    rw [e1, ← map_pow, ZMod.pow_card_pow]
  have h3 : s = 0 := by
    have h4 : (2 : K) * s = 0 := by linear_combination h1 - h2
    have h5 : (2 : K) ≠ 0 := by
      intro h
      have h6 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff K p] at h6
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h6)
    exact (mul_eq_zero.mp h4).resolve_left h5
  apply hinj
  rw [← nextCoeff_map hinj, hsum, h3, neg_zero, map_zero]

/-- The characteristic polynomial of a matrix over a field divides a power of every annihilating polynomial. -/
theorem charpoly_dvd_pow {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n K) (h : K[X]) (hB : aeval B h = 0) : B.charpoly ∣ h ^ Fintype.card n := by
  let L := AlgebraicClosure K
  let i : K →+* L := algebraMap K L
  rw [← Polynomial.map_dvd_map' i, Polynomial.map_pow, ← Matrix.charpoly_map]
  have hsplit : ((B.map i).charpoly).Splits := IsAlgClosed.splits _
  have hmon := Matrix.charpoly_monic (B.map i)
  have hcard : (B.map i).charpoly.roots.card = Fintype.card n := by
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  have hann : aeval (B.map i) (h.map i) = 0 := by
    have e1 : B.map i = (Algebra.ofId K L).mapMatrix B := rfl
    rw [aeval_map_algebraMap, e1, aeval_algHom_apply, hB, map_zero]
  have hfac : ∀ a ∈ (B.map i).charpoly.roots, (X - C a) ∣ h.map i := by
    intro a ha
    rw [dvd_iff_isRoot]
    have h0 : (B.map i).charpoly.IsRoot a := isRoot_of_mem_roots ha
    have hdet : (Matrix.scalar n a - B.map i).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact h0
    obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hev : (B.map i).mulVec v = a • v := by
      have := hmul
      rw [Matrix.sub_mulVec] at this
      have h2 : (Matrix.scalar n a).mulVec v = a • v := by
        ext j
        simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
      rw [h2] at this
      exact (sub_eq_zero.mp this).symm
    have key : ∀ g : L[X], (aeval (B.map i) g).mulVec v = g.eval a • v := by
      intro g
      induction g using Polynomial.induction_on' with
      | add f g hf hg => simp [Matrix.add_mulVec, hf, hg, add_smul]
      | monomial k c =>
        have hpow : ∀ k : ℕ, ((B.map i) ^ k).mulVec v = a ^ k • v := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, ← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
        simp [aeval_monomial, Matrix.smul_mulVec, hpow, smul_smul, Algebra.algebraMap_eq_smul_one]
    have h3 := key (h.map i)
    rw [hann, Matrix.zero_mulVec] at h3
    by_contra hne
    apply hv
    have h4 : ((h.map i).eval a)⁻¹ • ((h.map i).eval a • v) = v := by
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [← h4, ← h3, smul_zero]
  rw [hsplit.eq_prod_roots_of_monic hmon]
  have hprod := Multiset.prod_dvd_prod_of_dvd (fun a => X - C a) (fun _ => h.map i) hfac
  rwa [Multiset.map_const', Multiset.prod_replicate, hcard] at hprod

/-- A monic rational polynomial `c` that divides a power of a monic integer polynomial `h` has an integer next
coefficient. It is a multiple of the odd prime `p` when `h` divides a power of `X ^ p ^ r + X` modulo `p`. -/
theorem nextCoeff_of_cert {c : ℚ[X]} (hc : c.Monic) {h : ℤ[X]} (hm : h.Monic) {n : ℕ}
    (hdvd : c ∣ h.map (Int.castRingHom ℚ) ^ n) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {r e : ℕ}
    (hcert : h.map (Int.castRingHom (ZMod p)) ∣ (X ^ p ^ r + X) ^ e) :
    ∃ z : ℤ, c.nextCoeff = (p : ℚ) * z := by
  have hinj := RingHom.injective_int (algebraMap ℤ ℚ)
  have hdvd' : c ∣ (h ^ n).map (algebraMap ℤ ℚ) := by
    rw [Polynomial.map_pow]
    exact hdvd
  obtain ⟨c', hc'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ (hm.pow n) hdvd'
  rw [hc.leadingCoeff, C_1, mul_one] at hc'
  have hcm : c'.Monic := by
    apply monic_of_injective hinj
    rw [hc']
    exact hc
  have hint : c' ∣ h ^ n := by
    rw [← hc'] at hdvd'
    exact (Polynomial.map_dvd_map _ hinj hcm).mp hdvd'
  have h1 : (c'.map (Int.castRingHom (ZMod p))).nextCoeff = 0 := by
    apply nextCoeff_eq_zero_of_dvd hp2 (hcm.map _) (r := r) (e := e * n)
    have h0 := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hint
    rw [Polynomial.map_pow] at h0
    rw [pow_mul]
    exact h0.trans (pow_dvd_pow_of_dvd hcert _)
  have h2 : ((c'.nextCoeff : ℤ) : ZMod p) = 0 := by
    rw [← h1]
    exact (nextCoeff_map_eq_of_isUnit_leadingCoeff (Int.castRingHom (ZMod p))
      (by rw [hcm.leadingCoeff]; exact isUnit_one)).symm
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  refine ⟨z, ?_⟩
  rw [← hc', nextCoeff_map hinj, hz]
  simp

/-- **Trace obstruction modulo a prime.** Let `B` be a square rational matrix annihilated by a monic integer
polynomial `h`, and let `p` be an odd prime such that `h` divides a power of `X ^ p ^ r + X` modulo `p`. Then the
trace of `B` is an integer multiple of `p`. -/
theorem trace_dvd_of_cert {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℚ) {h : ℤ[X]}
    (hm : h.Monic) (hB : aeval B h = 0) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {r e : ℕ}
    (hcert : h.map (Int.castRingHom (ZMod p)) ∣ (X ^ p ^ r + X) ^ e) :
    ∃ z : ℤ, B.trace = (p : ℚ) * z := by
  have hB' : aeval B (h.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap, hB]
  obtain ⟨z, hz⟩ := nextCoeff_of_cert B.charpoly_monic hm (charpoly_dvd_pow B _ hB') hp2 hcert
  refine ⟨-z, ?_⟩
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, hz]
  simp

/-- A monic polynomial over a field that divides a power of a product splits into monic factors, one for every
factor of the product, each dividing the same power of its factor. -/
theorem exists_factors {K : Type*} [Field K] (hs : List K[X]) (n : ℕ) :
    ∀ χ : K[X], χ.Monic → χ ∣ hs.prod ^ n →
      ∃ cs : List K[X], List.Forall₂ (fun c h => c.Monic ∧ c ∣ h ^ n) cs hs ∧ χ = cs.prod := by
  classical
  induction hs with
  | nil =>
    intro χ hχ hdvd
    rw [List.prod_nil, one_pow] at hdvd
    exact ⟨[], List.Forall₂.nil, by rw [List.prod_nil]; exact hχ.eq_one_of_isUnit (isUnit_of_dvd_one hdvd)⟩
  | cons h hs ih =>
    intro χ hχ hdvd
    rw [List.prod_cons, mul_pow] at hdvd
    obtain ⟨w, hw⟩ := hdvd
    obtain ⟨d, A, Bz, χ₂, hbez, hχ₂, hdh⟩ :
        ∃ d A Bz χ₂ : K[X], d = χ * A + h ^ n * Bz ∧ χ = d * χ₂ ∧ d ∣ h ^ n := by
      obtain ⟨χ₂, hχ₂⟩ := EuclideanDomain.gcd_dvd_left χ (h ^ n)
      exact ⟨_, _, _, χ₂, EuclideanDomain.gcd_eq_gcd_ab χ (h ^ n), hχ₂,
        EuclideanDomain.gcd_dvd_right χ (h ^ n)⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hχ₂
      exact hχ.ne_zero hχ₂
    have hdiv : χ₂ ∣ hs.prod ^ n := by
      refine ⟨A * hs.prod ^ n + w * Bz, ?_⟩
      apply mul_left_cancel₀ hd0
      linear_combination (hs.prod ^ n) * hbez + Bz * hw + (A * hs.prod ^ n + w * Bz) * hχ₂
    set u := C (d.leadingCoeff)⁻¹ with hu
    have hlc : d.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd0
    have hc1 : (d * u).Monic := monic_mul_leadingCoeff_inv hd0
    have hχeq : χ = d * u * (C d.leadingCoeff * χ₂) := by
      have : u * C d.leadingCoeff = 1 := by rw [hu, ← C_mul, inv_mul_cancel₀ hlc, C_1]
      calc χ = d * χ₂ := hχ₂
        _ = d * (u * C d.leadingCoeff) * χ₂ := by rw [this, mul_one]
        _ = d * u * (C d.leadingCoeff * χ₂) := by ring
    have hc2 : (C d.leadingCoeff * χ₂).Monic := hc1.of_mul_monic_left (hχeq ▸ hχ)
    have hdiv2 : C d.leadingCoeff * χ₂ ∣ hs.prod ^ n :=
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc)).mul_left_dvd.mpr hdiv
    obtain ⟨cs, hcs, hprod⟩ := ih _ hc2 hdiv2
    refine ⟨d * u :: cs, List.Forall₂.cons ⟨hc1, ?_⟩ hcs, by rw [List.prod_cons, ← hprod]; exact hχeq⟩
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))).mul_right_dvd.mpr hdh

end LeapsInBounds.Proofs.BookRamseyGen.ModTrace
