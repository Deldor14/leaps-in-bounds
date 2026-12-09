module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Multiplicity of an eigenvalue from traces

Let `A` be a real symmetric matrix that is a root of `(X - d) F`, with
`F = ∑ fᵢ Xⁱ` of degree at most `k`, and suppose the traces of `A⁰, …, Aᵏ`
are known. For a root `λ` of `F`, the trace of `p(A)`, for `p = (X - d) F / (X - λ)`,
computed from the eigenvalues and from these traces, gives a relation for the number `m` of
eigenvalues equal to `λ`, which determines `m` when `λ ≠ d` is a simple root:

`m (λ - d) F'(λ) = ∑ᵢ fᵢ ∑_{a<i} λ^(i-1-a) (tr A^(a+1) - d tr A^a)`.
-/

public section

namespace LeapsInBounds.Proofs.DegreeDiameterDamerell

open Polynomial Matrix Finset

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

lemma aeval_diagonal (v : Fin n → ℝ) (p : ℝ[X]) :
    aeval (diagonal v) p = diagonal fun i => p.eval (v i) := by
  have : diagonal v = diagonalAlgHom ℝ v := rfl
  rw [this, aeval_algHom_apply, aeval_pi_apply]
  rfl

lemma aeval_eq_conj (hA : A.IsHermitian) (p : ℝ[X]) :
    aeval A p = (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary)
      (diagonal fun i => p.eval (hA.eigenvalues i)) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [aeval_algHom_apply, aeval_diagonal]
  rfl

lemma trace_aeval (hA : A.IsHermitian) (p : ℝ[X]) :
    (aeval A p).trace = ∑ i, p.eval (hA.eigenvalues i) := by
  rw [aeval_eq_conj hA, trace_map', trace_diagonal]

lemma eval_eigenvalue_eq_zero (hA : A.IsHermitian) {P : ℝ[X]} (hP : aeval A P = 0)
    (i : Fin n) : P.eval (hA.eigenvalues i) = 0 := by
  rw [aeval_eq_conj hA] at hP
  have := congrFun (congrFun ((map_eq_zero_iff _ (EquivLike.injective _)).mp hP) i) i
  simpa using this

/-- The polynomial `(F - F(λ)) / (X - λ)`, for `F = ∑_{i ≤ k} fᵢ Xⁱ`. -/
noncomputable def quot (f : ℕ → ℝ) (k : ℕ) (l : ℝ) : ℝ[X] :=
  ∑ i ∈ range (k + 1), C (f i) * ∑ a ∈ range i, X ^ a * C l ^ (i - 1 - a)

lemma quot_mul (f : ℕ → ℝ) (k : ℕ) (l : ℝ) :
    quot f k l * (X - C l) =
      ∑ i ∈ range (k + 1), C (f i) * X ^ i - C (∑ i ∈ range (k + 1), f i * l ^ i) := by
  calc quot f k l * (X - C l) = ∑ i ∈ range (k + 1), C (f i) * (X ^ i - C l ^ i) := by
        rw [quot, sum_mul]
        exact sum_congr rfl fun i _ => by rw [mul_assoc, geom_sum₂_mul]
    _ = _ := by simp [mul_sub, sum_sub_distrib, map_sum]

lemma eval_quot (f : ℕ → ℝ) (k : ℕ) (l : ℝ) :
    (quot f k l).eval l = ∑ i ∈ range (k + 1), f i * (i * l ^ (i - 1)) := by
  simp only [quot, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  rw [sum_congr rfl fun a ha => (pow_add l a (i - 1 - a)).symm.trans
    (by rw [show a + (i - 1 - a) = i - 1 by have := mem_range.mp ha; omega])]
  simp

/-- For a root `λ` of `F`, some natural number `m` satisfies
`m (λ - d) F'(λ) = ∑ᵢ fᵢ ∑_{a<i} λ^(i-1-a) (tr A^(a+1) - d tr A^a)`. The proof takes `m` to be
the number of eigenvalues equal to `λ`, but the statement keeps only that `m` is a natural
number, which is all that Damerell's argument needs. -/
theorem multiplicity_relation (hA : A.IsHermitian) (d : ℝ) (f : ℕ → ℝ) (k : ℕ)
    (hP : aeval A ((X - C d) * ∑ i ∈ range (k + 1), C (f i) * X ^ i) = 0) (l : ℝ)
    (hl : ∑ i ∈ range (k + 1), f i * l ^ i = 0) :
    ∃ m : ℕ, (m : ℝ) * ((l - d) * ∑ i ∈ range (k + 1), f i * (i * l ^ (i - 1))) =
      ∑ i ∈ range (k + 1), f i * ∑ a ∈ range i,
        l ^ (i - 1 - a) * ((A ^ (a + 1)).trace - d * (A ^ a).trace) := by
  classical
  set p : ℝ[X] := (X - C d) * quot f k l with hp
  have hF : ∑ i ∈ range (k + 1), C (f i) * X ^ i = quot f k l * (X - C l) := by
    rw [quot_mul]
    have : (∑ i ∈ range (k + 1), f i * l ^ i) = 0 := hl
    rw [this, map_zero, sub_zero]
  -- each eigenvalue other than `λ` is a root of `p`
  have hroot (j : Fin n) (hj : hA.eigenvalues j ≠ l) : p.eval (hA.eigenvalues j) = 0 := by
    have h := eval_eigenvalue_eq_zero hA hP j
    rw [hF] at h
    have h' : p.eval (hA.eigenvalues j) * (hA.eigenvalues j - l) = 0 := by
      rw [← h, hp]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hj)
  refine ⟨#{j | hA.eigenvalues j = l}, ?_⟩
  have h1 : (aeval A p).trace = #{j | hA.eigenvalues j = l} * ((l - d) * (quot f k l).eval l) := by
    rw [trace_aeval hA, ← sum_filter_add_sum_filter_not univ (fun j => hA.eigenvalues j = l)]
    rw [sum_eq_zero (s := filter (fun j => ¬hA.eigenvalues j = l) univ)
      (fun j hj => hroot j (mem_filter.mp hj).2), add_zero]
    rw [sum_congr rfl (g := fun _ => (l - d) * (quot f k l).eval l)
      (fun j hj => by rw [(mem_filter.mp hj).2, hp]; simp)]
    simp
  have h2 : (aeval A p).trace = ∑ i ∈ range (k + 1), f i * ∑ a ∈ range i,
      l ^ (i - 1 - a) * ((A ^ (a + 1)).trace - d * (A ^ a).trace) := by
    simp only [hp, quot, map_mul, map_sub, aeval_X, aeval_C, map_sum, map_pow, mul_sum,
      trace_sum, Algebra.algebraMap_eq_smul_one]
    refine sum_congr rfl fun i _ => ?_
    refine sum_congr rfl fun a _ => ?_
    simp only [smul_pow, one_pow, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_mul,
      trace_sub, trace_smul, smul_eq_mul, ← pow_succ']
    ring
  rw [← h2, h1, eval_quot]

end LeapsInBounds.Proofs.DegreeDiameterDamerell
