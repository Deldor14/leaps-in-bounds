module

public import LeapsInBounds.Proofs.BookRamseyGen.ModTraceCore
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Book Ramsey cells: the trace obstruction for a pair of integer matrices

Let `C` and `D` be integer matrices on a finite set `V` of size `N`. Assume that `C` is symmetric with all row
sums `ρ`, that `D` is symmetric and non-negative with zero diagonal and all row sums `2`, and that
`C * C = κ + β J - e D` with `e ≥ 0`, where `J` is the all-ones matrix. If the kernel checks `checkT` and
`checkCerts` pass, then the odd prime `q` divides `tr C - ρ` (`modtrace_matrix`).

Proof. Put `Q = 1 - J / N` and `B = C Q`, a rational symmetric matrix with `B 1 = 0` and `tr B = tr C - ρ`.
For a coefficient list `f` of length `m + 1` we have `Q g(C) = (-e)^m Q f(D)` with `g = homL e κ f`
(`proj_hom`), so `X * ∏ g` annihilates `B` (`annihilator`). Every real eigenvalue `θ ≠ 0` of `B` has an
eigenvector with sum zero, and then `θ ^ 2 ≤ κ + 2 e` (`eig_bound`). Now apply `trace_of_certs`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen.ModTrace
open Polynomial Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Evaluation of coefficient lists at a rational matrix -/

/-- The value of a coefficient list at a rational matrix. -/
def evM (M : Matrix V V ℚ) : List ℤ → Matrix V V ℚ
  | [] => 0
  | c :: l => (c : ℚ) • (1 : Matrix V V ℚ) + M * evM M l

theorem aeval_toPoly (M : Matrix V V ℚ) (l : List ℤ) :
    aeval M ((toPoly l).map (Int.castRingHom ℚ)) = evM M l := by
  induction l with
  | nil => simp [toPoly, evM]
  | cons c l ih =>
    simp only [toPoly, evM, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_X, map_add, map_mul,
      aeval_C, aeval_X, ih, Algebra.algebraMap_eq_smul_one, Int.coe_castRingHom]

theorem evM_homL_cons (M : Matrix V V ℚ) (e κ c : ℤ) (f : List ℤ) :
    evM M (homL e κ (c :: f)) =
      ((c : ℚ) * (-(e : ℚ)) ^ f.length) • (1 : Matrix V V ℚ) +
        (M * M - (κ : ℚ) • (1 : Matrix V V ℚ)) * evM M (homL e κ f) := by
  rw [← aeval_toPoly, toPoly_homL_cons, ← aeval_toPoly]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
    map_X, map_add, map_mul, map_sub, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Int.coe_castRingHom, Int.cast_neg, pow_two]
  rw [smul_pow, one_pow, smul_mul_smul_comm, mul_one]

theorem commute_evM {Q M : Matrix V V ℚ} (h : Q * M = M * Q) (l : List ℤ) : Q * evM M l = evM M l * Q := by
  induction l with
  | nil => simp [evM]
  | cons c l ih =>
    rw [evM, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← mul_assoc, h, mul_assoc, ih,
      mul_assoc]

/-- `Q g(C) = (-e)^m Q f(D)` for `g = homL e κ f`. -/
theorem proj_hom {Cq Dq Q : Matrix V V ℚ} {κ e : ℤ}
    (h1 : Q * (Cq * Cq - (κ : ℚ) • (1 : Matrix V V ℚ)) = (-(e : ℚ)) • (Q * Dq))
    (h2 : Q * Dq = Dq * Q) (f : List ℤ) :
    Q * evM Cq (homL e κ f) = (-(e : ℚ)) ^ (f.length - 1) • (Q * evM Dq f) := by
  induction f with
  | nil => simp [homL, evM]
  | cons c f ih =>
    have hA : Q * evM Cq (homL e κ (c :: f)) =
        ((c : ℚ) * (-(e : ℚ)) ^ f.length) • Q + (-(e : ℚ)) • (Dq * (Q * evM Cq (homL e κ f))) := by
      rw [evM_homL_cons, mul_add, mul_smul_comm, mul_one, ← mul_assoc, h1, smul_mul_assoc, h2, mul_assoc]
    have hB : Q * evM Dq (c :: f) = (c : ℚ) • Q + Dq * (Q * evM Dq f) := by
      rw [evM, mul_add, mul_smul_comm, mul_one, ← mul_assoc, h2, mul_assoc]
    rw [hA, hB, ih, List.length_cons, Nat.add_sub_cancel, smul_add, smul_smul]
    congr 1
    · rw [mul_comm]
    · cases f with
      | nil => simp [evM]
      | cons d f => rw [mul_smul_comm, smul_smul, List.length_cons, Nat.add_sub_cancel, ← pow_succ']

/-- The products over a list of factors. -/
theorem proj_prod {Cq Dq Q : Matrix V V ℚ} {κ e : ℤ}
    (h1 : Q * (Cq * Cq - (κ : ℚ) • (1 : Matrix V V ℚ)) = (-(e : ℚ)) • (Q * Dq))
    (h2 : Q * Dq = Dq * Q) (L : List (List ℤ)) :
    ∃ s : ℚ, Q * (L.map (fun f => evM Cq (homL e κ f))).prod = s • (Q * (L.map (evM Dq)).prod) := by
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons f L ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨(-(e : ℚ)) ^ (f.length - 1) * s, ?_⟩
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc, proj_hom h1 h2,
      smul_mul_assoc, commute_evM h2, mul_assoc, hs, mul_smul_comm, smul_smul, ← mul_assoc (evM Dq f),
      ← commute_evM h2 f, mul_assoc]

theorem aeval_prod_toPoly (M : Matrix V V ℚ) (L : List (List ℤ)) :
    aeval M (((L.map toPoly).prod).map (Int.castRingHom ℚ)) = (L.map (evM M)).prod := by
  induction L with
  | nil => simp
  | cons f L ih => simp only [List.map_cons, List.prod_cons, Polynomial.map_mul, map_mul, ih, aeval_toPoly]

theorem aeval_prod_homL (M : Matrix V V ℚ) (e κ : ℤ) (L : List (List ℤ)) :
    aeval M (((L.map (fun f => toPoly (homL e κ f))).prod).map (Int.castRingHom ℚ)) =
      (L.map (fun f => evM M (homL e κ f))).prod := by
  induction L with
  | nil => simp
  | cons f L ih => simp only [List.map_cons, List.prod_cons, Polynomial.map_mul, map_mul, ih, aeval_toPoly]

/-- For an idempotent `Q` that commutes with `C`, polynomials in `C Q` and in `C` agree after `Q`. -/
theorem proj_aeval {Cq Q : Matrix V V ℚ} (hQ : Q * Q = Q) (hc : Q * Cq = Cq * Q) (P : ℚ[X]) :
    Q * aeval (Cq * Q) P = Q * aeval Cq P := by
  have hpow : ∀ n : ℕ, Q * Cq ^ n = Cq ^ n * Q := fun n => ((show Commute Q Cq from hc).pow_right n).eq
  have key : ∀ n : ℕ, Q * (Cq * Q) ^ n = Q * Cq ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc Q * (Cq * Q) ^ (n + 1) = Q * (Cq * Q) ^ n * (Cq * Q) := by rw [pow_succ, mul_assoc]
        _ = Q * Cq ^ n * (Cq * Q) := by rw [ih]
        _ = Q * Cq ^ (n + 1) * Q := by rw [pow_succ]; simp only [mul_assoc]
        _ = Cq ^ (n + 1) * (Q * Q) := by rw [hpow, mul_assoc]
        _ = Q * Cq ^ (n + 1) := by rw [hQ, hpow]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, mul_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul,
      one_mul, mul_smul_comm, mul_smul_comm, key]

/-- `X * ∏ g` annihilates `C Q`. -/
theorem annihilator {Cq Dq Q : Matrix V V ℚ} {κ e : ℤ} (hQ : Q * Q = Q) (hc : Q * Cq = Cq * Q)
    (h1 : Q * (Cq * Cq - (κ : ℚ) • (1 : Matrix V V ℚ)) = (-(e : ℚ)) • (Q * Dq))
    (h2 : Q * Dq = Dq * Q) (L : List (List ℤ)) (hD : (L.map (evM Dq)).prod = 0) :
    aeval (Cq * Q) ((X * (L.map (fun f => toPoly (homL e κ f))).prod).map (Int.castRingHom ℚ)) = 0 := by
  obtain ⟨s, hs⟩ := proj_prod h1 h2 (κ := κ) (e := e) (Cq := Cq) L
  rw [Polynomial.map_mul, map_X, map_mul, aeval_X, mul_assoc, proj_aeval hQ hc, aeval_prod_homL, hs, hD,
    mul_zero, smul_zero, mul_zero]

/-- Integer and rational evaluation agree. -/
theorem aeval_mapMatrix (D : Matrix V V ℤ) (P : ℤ[X]) :
    aeval ((Int.castRingHom ℚ).mapMatrix D) (P.map (Int.castRingHom ℚ)) =
      (Int.castRingHom ℚ).mapMatrix (aeval D P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, map_mul, map_pow, eq_intCast (algebraMap ℤ (Matrix V V ℤ)) a,
      map_intCast, eq_intCast (Int.castRingHom ℚ) a, map_intCast]

/-! ## The eigenvalue bound -/

/-- A real eigenvalue `θ ≠ 0` of `C - (ρ / N) J` has `θ ^ 2 ≤ κ + 2 e`. -/
theorem eig_bound (c d : V → V → ℝ) (κ β e ρ θ : ℝ) (u : V → ℝ)
    (hcol : ∀ j, ∑ i, c i j = ρ) (hd0 : ∀ i j, 0 ≤ d i j) (hds : ∀ i j, d i j = d j i)
    (hdrow : ∀ i, ∑ j, d i j = 2)
    (hsq : ∀ j k, ∑ i, c i j * c i k = (if j = k then κ else 0) + β - e * d j k)
    (he : 0 ≤ e) (hN : (0 : ℝ) < Fintype.card V) (hu : u ≠ 0)
    (heig : ∀ i, ∑ j, c i j * u j - ρ / Fintype.card V * ∑ j, u j = θ * u i) (hθ : θ ≠ 0) :
    θ ^ 2 ≤ κ + 2 * e := by
  -- the eigenvector has sum zero
  have h1 : ∑ i, ∑ j, c i j * u j = ρ * ∑ j, u j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul, hcol]
  have h2 : ∑ i, (∑ j, c i j * u j - ρ / Fintype.card V * ∑ j, u j) = θ * ∑ j, u j :=
    (Finset.sum_congr rfl (fun i _ => heig i)).trans (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have hS : ∑ j, u j = 0 := by
    have h3 : θ * ∑ j, u j = 0 := by
      rw [← h2]
      field_simp
      ring
    exact (mul_eq_zero.mp h3).resolve_left hθ
  have heig' : ∀ i, ∑ j, c i j * u j = θ * u i := by
    intro i
    have := heig i
    rw [hS, mul_zero, sub_zero] at this
    exact this
  -- the quadratic form of `C ^ 2`
  have hquad : ∑ i, (∑ j, c i j * u j) ^ 2 = ∑ j, ∑ k, (∑ i, c i j * c i k) * (u j * u k) := by
    have e1 : ∀ i, (∑ j, c i j * u j) ^ 2 = ∑ j, ∑ k, c i j * c i k * (u j * u k) := by
      intro i
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => by rw [Finset.sum_mul])
  have hT : ∑ i, (∑ j, c i j * u j) ^ 2 = θ ^ 2 * ∑ i, u i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [heig' i]; ring)
  have hR : ∑ j, ∑ k, (∑ i, c i j * c i k) * (u j * u k) =
      κ * ∑ i, u i ^ 2 - e * ∑ j, ∑ k, d j k * (u j * u k) := by
    have e2 : ∀ j k, (∑ i, c i j * c i k) * (u j * u k) =
        (if j = k then κ * (u j * u k) else 0) + β * (u j * u k) - e * (d j k * (u j * u k)) := by
      intro j k
      rw [hsq]
      split_ifs <;> ring
    simp_rw [e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    rw [hS]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, ← sq]
  -- `u D u ≥ -2 u u`
  have hW : 0 ≤ 4 * ∑ i, u i ^ 2 + 2 * ∑ j, ∑ k, d j k * (u j * u k) := by
    have a1 : ∑ j, ∑ k, d j k * u j ^ 2 = 2 * ∑ i, u i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [← Finset.sum_mul, hdrow])
    have a2 : ∑ j, ∑ k, d j k * u k ^ 2 = 2 * ∑ i, u i ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_mul, ← hdrow k]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => hds j k)
    have a3 : ∑ j, ∑ k, d j k * (u j + u k) ^ 2 =
        4 * ∑ i, u i ^ 2 + 2 * ∑ j, ∑ k, d j k * (u j * u k) := by
      have e4 : ∀ j k, d j k * (u j + u k) ^ 2 =
          d j k * u j ^ 2 + d j k * u k ^ 2 + 2 * (d j k * (u j * u k)) := by
        intro j k
        ring
      simp_rw [e4, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [a1, a2]
      ring
    rw [← a3]
    exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => mul_nonneg (hd0 j k) (sq_nonneg _)))
  have hTpos : 0 < ∑ i, u i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have h4 : u i ^ 2 ≤ ∑ j, u j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
    have h5 : 0 < u i ^ 2 := sq_pos_iff.mpr (by simpa using hi)
    linarith
  have hmain : θ ^ 2 * ∑ i, u i ^ 2 ≤ (κ + 2 * e) * ∑ i, u i ^ 2 := by
    rw [← hT, hquad, hR]
    nlinarith
  exact le_of_mul_le_mul_right hmain hTpos

/-! ## The main theorem -/

/-- **Trace obstruction for integer matrices.** Let `C` be a symmetric integer matrix with row sums `ρ`, let `D`
be symmetric and non-negative with zero diagonal and row sums `2`, and let `C * C = κ + β J - e D` with `e ≥ 0`.
If the kernel checks pass for the bound `(N - 1) ^ 2 (κ + 2 e)` and the odd prime `q`, then `q` divides
`tr C - ρ`. -/
theorem modtrace_matrix [Nonempty V] (C D : Matrix V V ℤ) (ρ κ β e : ℤ) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hC : ∀ u v, C u v = C v u) (hrow : ∀ v, ∑ u, C v u = ρ) (hD : TwoReg D) (he : 0 ≤ e)
    (hκ : 0 ≤ κ + 2 * e)
    (hsq : C * C = κ • (1 : Matrix V V ℤ) + β • Matrix.of (fun _ _ => (1 : ℤ)) - e • D)
    (fs : List (List ℤ)) (certs : List (ℕ × ℕ × ℕ × List ℕ))
    (hT : checkT fs (Fintype.card V) = true)
    (hcert : checkCerts (((Fintype.card V : ℤ) - 1) ^ 2 * (κ + 2 * e)) q e κ fs certs = true) :
    (q : ℤ) ∣ C.trace - ρ := by
  classical
  have hN : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨J, hJ⟩ : ∃ J : Matrix V V ℚ, ∀ i j, J i j = 1 := ⟨Matrix.of (fun _ _ => 1), fun _ _ => rfl⟩
  obtain ⟨Cq, hCq⟩ : ∃ Cq : Matrix V V ℚ, Cq = (Int.castRingHom ℚ).mapMatrix C := ⟨_, rfl⟩
  obtain ⟨Dq, hDq⟩ : ∃ Dq : Matrix V V ℚ, Dq = (Int.castRingHom ℚ).mapMatrix D := ⟨_, rfl⟩
  have hCe : ∀ i j, Cq i j = (C i j : ℚ) := fun i j => by rw [hCq]; rfl
  have hDe : ∀ i j, Dq i j = (D i j : ℚ) := fun i j => by rw [hDq]; rfl
  have hcolC : ∀ j, ∑ i, C i j = ρ := fun j => by
    rw [← hrow j]
    exact Finset.sum_congr rfl (fun i _ => hC i j)
  have hJJ : J * J = (Fintype.card V : ℚ) • J := by
    ext i j
    simp [Matrix.mul_apply, hJ]
  have hCJ : Cq * J = (ρ : ℚ) • J := by
    ext i j
    simp only [Matrix.mul_apply, hJ, mul_one, hCe, Matrix.smul_apply, smul_eq_mul]
    exact_mod_cast hrow i
  have hJC : J * Cq = (ρ : ℚ) • J := by
    ext i j
    simp only [Matrix.mul_apply, hJ, one_mul, hCe, Matrix.smul_apply, smul_eq_mul, mul_one]
    exact_mod_cast hcolC j
  have hDJ : Dq * J = (2 : ℚ) • J := by
    ext i j
    simp only [Matrix.mul_apply, hJ, mul_one, hDe, Matrix.smul_apply, smul_eq_mul]
    exact_mod_cast hD.row i
  have hJD : J * Dq = (2 : ℚ) • J := by
    ext i j
    simp only [Matrix.mul_apply, hJ, one_mul, hDe, Matrix.smul_apply, smul_eq_mul, mul_one]
    exact_mod_cast hD.col_sum j
  have hsqQ : Cq * Cq = (κ : ℚ) • (1 : Matrix V V ℚ) + (β : ℚ) • J - (e : ℚ) • Dq := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hsq i) j)
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, mul_one] at h
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_one, hCe, hDe, hJ]
    push_cast at h
    exact h
  -- the projection
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix V V ℚ, Q = 1 - (Fintype.card V : ℚ)⁻¹ • J := ⟨_, rfl⟩
  have hQJ : Q * J = 0 := by
    rw [hQdef, sub_mul, one_mul, smul_mul_assoc, hJJ, smul_smul, inv_mul_cancel₀ hN, one_smul, sub_self]
  have hQQ : Q * Q = Q := by
    calc Q * Q = Q * (1 - (Fintype.card V : ℚ)⁻¹ • J) := by rw [← hQdef]
      _ = Q := by rw [mul_sub, mul_one, mul_smul_comm, hQJ, smul_zero, sub_zero]
  have hc : Q * Cq = Cq * Q := by
    rw [hQdef, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hJC, hCJ]
  have h2 : Q * Dq = Dq * Q := by
    rw [hQdef, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hJD, hDJ]
  have h1 : Q * (Cq * Cq - (κ : ℚ) • (1 : Matrix V V ℚ)) = (-(e : ℚ)) • (Q * Dq) := by
    have h3 : (κ : ℚ) • (1 : Matrix V V ℚ) + (β : ℚ) • J - (e : ℚ) • Dq - (κ : ℚ) • (1 : Matrix V V ℚ) =
        (β : ℚ) • J - (e : ℚ) • Dq := by abel
    rw [hsqQ, h3, mul_sub, mul_smul_comm, mul_smul_comm, hQJ, smul_zero, zero_sub, neg_smul]
  -- the annihilator
  have hF : aeval D (((cycFull fs).map toPoly).prod) = 0 :=
    hD.aeval_eq_zero _ (fun g hg1 hgN => checkT_spec hT g hg1 hgN)
  have hDprod : ((cycFull fs).map (evM Dq)).prod = 0 := by
    have h3 := aeval_mapMatrix D (((cycFull fs).map toPoly).prod)
    rw [hF, map_zero, ← hDq] at h3
    rw [← aeval_prod_toPoly]
    exact h3
  have hann := annihilator hQQ hc h1 h2 (cycFull fs) hDprod
  have hBeq : Cq * Q = Cq - ((Fintype.card V : ℚ)⁻¹ * ρ) • J := by
    rw [hQdef, mul_sub, mul_one, mul_smul_comm, hCJ, smul_smul]
  have hBe : ∀ i j, (Cq * Q) i j = (C i j : ℚ) - (Fintype.card V : ℚ)⁻¹ * ρ := by
    intro i j
    rw [hBeq, Matrix.sub_apply, Matrix.smul_apply, hCe, hJ, smul_eq_mul, mul_one]
  have hdet : (Cq * Q).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, fun h => ?_, ?_⟩
    · have := congrFun h (Classical.arbitrary V)
      simp at this
    · funext i
      have := congrFun (congrFun (show Cq * Q * J = 0 by rw [mul_assoc, hQJ, mul_zero]) i)
        (Classical.arbitrary V)
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hJ] using this
  -- real eigenvalues
  have hherm : ((Cq * Q).map (algebraMap ℚ ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.map_apply, hBe, hBe, hC i j]
  have hsplit : ((Cq * Q).charpoly.map (algebraMap ℚ ℝ)).Splits := by
    rw [← Matrix.charpoly_map]
    exact hherm.splits_charpoly
  have hroot : ∀ θ : ℝ, ((Cq * Q).charpoly.map (algebraMap ℚ ℝ)).IsRoot θ → θ ^ 2 ≤ ((κ + 2 * e : ℤ) : ℝ) := by
    intro θ hθ
    by_cases h0 : θ = 0
    · rw [h0, zero_pow two_ne_zero]
      exact_mod_cast hκ
    rw [← Matrix.charpoly_map, IsRoot, Matrix.eval_charpoly] at hθ
    obtain ⟨u, hu, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hθ
    have hb := eig_bound (fun i j => (C i j : ℝ)) (fun i j => (D i j : ℝ)) κ β e ρ θ u
      (fun j => by exact_mod_cast hcolC j) (fun i j => by exact_mod_cast hD.nonneg i j)
      (fun i j => by rw [hD.symm i j]) (fun i => by exact_mod_cast hD.row i)
      (fun j k => by
        have h := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hsq j) k)
        simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul, mul_one] at h
        push_cast at h
        have h' : (κ : ℝ) * (if j = k then 1 else 0) = if j = k then (κ : ℝ) else 0 := by
          split_ifs <;> simp
        rw [h'] at h
        rw [← h]
        exact Finset.sum_congr rfl (fun i _ => congrArg (fun t : ℤ => (t : ℝ) * (C i k : ℝ)) (hC i j)))
      (by exact_mod_cast he) (by exact_mod_cast Fintype.card_pos) hu
      (fun i => by
        have hi := congrFun hmul i
        rw [Matrix.sub_mulVec] at hi
        have hs1 : ((Matrix.scalar V θ) *ᵥ u) i = θ * u i := by
          simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
        have hs2 : (((Cq * Q).map (algebraMap ℚ ℝ)) *ᵥ u) i =
            ∑ j, (C i j : ℝ) * u j - ρ / Fintype.card V * ∑ j, u j := by
          have e1 : ∀ j, ((Cq * Q).map (algebraMap ℚ ℝ)) i j * u j =
              (C i j : ℝ) * u j - ρ / Fintype.card V * u j := by
            intro j
            rw [Matrix.map_apply, hBe]
            simp
            ring
          simp only [Matrix.mulVec, dotProduct]
          simp_rw [e1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hi' : ((Matrix.scalar V θ) *ᵥ u) i - (((Cq * Q).map (algebraMap ℚ ℝ)) *ᵥ u) i = 0 := hi
        rw [hs1, hs2] at hi'
        linarith) h0
    exact_mod_cast hb
  have hbound : ((Fintype.card V : ℝ) - 1) ^ 2 * ((κ + 2 * e : ℤ) : ℝ) ≤
      (((Fintype.card V : ℤ) - 1) ^ 2 * (κ + 2 * e) : ℤ) := by
    push_cast
    exact le_rfl
  have hgood : ∀ g ∈ (cycFull fs).map (fun f => toPoly (homL e κ f)),
      GoodCert (((Fintype.card V : ℤ) - 1) ^ 2 * (κ + 2 * e)) q g := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact checkCerts_spec hcert f (mem_of_mem_cycFull hf)
  obtain ⟨z, hz⟩ := trace_of_certs (Cq * Q) _ hq hq2 hann hdet hsplit hroot hbound hgood
  have htr : (Cq * Q).trace = (C.trace : ℚ) - ρ := by
    rw [hBeq, Matrix.trace_sub, Matrix.trace_smul]
    have t1 : Cq.trace = (C.trace : ℚ) := by
      simp only [Matrix.trace, Matrix.diag_apply, hCe]
      push_cast
      rfl
    have t2 : J.trace = (Fintype.card V : ℚ) := by
      simp [Matrix.trace, hJ]
    rw [t1, t2, smul_eq_mul]
    field_simp
  have hfin : ((C.trace - ρ : ℤ) : ℚ) = ((q * z : ℤ) : ℚ) := by
    push_cast
    rw [← htr, hz]
  exact ⟨z, by exact_mod_cast hfin⟩

end LeapsInBounds.Proofs.BookRamseyGen.ModTrace
