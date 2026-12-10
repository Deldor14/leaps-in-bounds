module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.PID
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic

/-!
# Trace inequalities for a rational symmetric matrix with a square-root subspace

Let `M` be a rational symmetric matrix, `κ` a rational number that is not a square, and `Q` the orthogonal
projector onto a subspace `U` on which `M^2 = κ`. Let `e` be a vector with `e ⊥ U` and `M e ⊥ U`. The subspace
`V = U + M U` is `M`-invariant, `M^2 = κ` on `V` and `V ⊥ e`. By the quadratic trace lemma, `m = dim V` is even
and `M` has trace zero on `V`. Let `P` be the orthogonal projector onto `V`. The Cauchy--Schwarz inequality for
the Frobenius inner product, applied to the projectors `P - Q` and `1 - P - e e^T / (e . e)`, gives
(`tight_trace_bounds`), with `h = m - tr Q`:

* `tr(Q M)^2 <= h (κ h - κ tr Q + tr(Q M Q M))`;
* `(tr M - (e . M e)/ν)^2 <= (n - 1 - m) (tr M^2 - κ m - 2 (M e . M e)/ν + (e . M e)^2/ν^2)`, `ν = e . e`.

The quadratic trace lemma is that of tre1d's `RationalQuadraticTrace.lean` (leaps-in-bounds pull request 334),
copied from `LeapsInBounds.Proofs.BookRamsey410`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen

section QuadraticTrace
open Polynomial
variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- An endomorphism whose square is a nonsquare scalar has trace zero and even dimension. -/
theorem quadratic_trace_zero_and_even (T : Module.End F M) {a : F}
    (ha : ¬ IsSquare a) (hT : ∀ x, T (T x) = a • x) :
    LinearMap.trace F M T = 0 ∧ Even (Module.finrank F M) := by
  classical
  let p : F[X] := X ^ 2 - C a
  have hp : Irreducible p := irreducible_X_pow_sub_C_of_prime Nat.prime_two fun x hx =>
    ha ⟨x, by simpa [pow_two] using hx.symm⟩
  have hmonic : p.Monic := monic_X_pow_sub_C a (by decide)
  have hdegree : p.natDegree = 2 := natDegree_X_pow_sub_C a
  let K := AdjoinRoot p
  let : Fact (Irreducible p) := ⟨hp⟩
  let : Field K := inferInstanceAs (Field (AdjoinRoot p))
  let : Algebra F K := inferInstanceAs (Algebra F (AdjoinRoot p))
  let r : K := AdjoinRoot.root p
  have hr : r ^ 2 = algebraMap F K a := by
    have h := AdjoinRoot.eval₂_root p
    simpa [p, r, sub_eq_zero, ← AdjoinRoot.algebraMap_eq] using h
  have heval : aeval T p = 0 := by
    have hmul : T ^ 2 = algebraMap F (Module.End F M) a := by
      ext x
      exact hT x
    simp [p, hmul]
  have hfactor (q : F[X]) (hq : q ∈ Ideal.span {p}) : aeval T q = 0 := by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hq
    rw [map_mul, heval, zero_mul]
  let action : K →+* Module.End F M :=
    Ideal.Quotient.lift (Ideal.span {p}) (aeval T).toRingHom hfactor
  have hmk (q : F[X]) : action (AdjoinRoot.mk p q) = aeval T q := rfl
  let : Module K M := Module.compHom M action
  have hbase (s : F) (x : M) : algebraMap F K s • x = s • x := by
    change (action (algebraMap F K s)) x = s • x
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, hmk, aeval_C]
    rfl
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_smul hbase
  let : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite F K M
  have haction (x : M) : T x = r • x := by
    change T x = action (AdjoinRoot.root p) x
    rw [← AdjoinRoot.mk_X, hmk, aeval_X]
  let b : Module.Basis (Fin 2) F K := (AdjoinRoot.powerBasis' hmonic).basis.reindex
    (finCongr hdegree)
  have hb (i : Fin 2) : b i = r ^ (i : ℕ) := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  have hb0 : b 0 = 1 := by simpa using hb 0
  have hb1 : b 1 = r := by simpa using hb 1
  let c := Module.finBasis K M
  let basis := b.smulTower c
  constructor
  · rw [LinearMap.trace_eq_matrix_trace F basis, Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    rcases i with ⟨i, j⟩
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, basis, Module.Basis.smulTower_repr_mk,
      Module.Basis.smulTower_apply, haction, ← mul_smul, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    fin_cases i
    · change b.repr (r * b 0) 0 = 0
      rw [hb0, mul_one, ← hb1, Module.Basis.repr_self]
      simp
    · change b.repr (r * b 1) 1 = 0
      rw [hb1, ← pow_two, hr]
      rw [← mul_one (algebraMap F K a), ← Algebra.smul_def, ← hb0, map_smul,
        Finsupp.smul_apply, Module.Basis.repr_self]
      simp
  · rw [Module.finrank_eq_card_basis basis, Fintype.card_prod, Fintype.card_fin]
    exact even_two_mul _

end QuadraticTrace

section Projector
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev dotForm : LinearMap.BilinForm ℚ (ι → ℚ) := dotProductBilin ℚ ℚ

omit [DecidableEq ι] in
private theorem dotForm_isCompl (U : Submodule ℚ (ι → ℚ)) :
    IsCompl U (dotForm.orthogonal U) := by
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := dotForm) ?_).mpr
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hx, horth⟩
    rw [dotProduct_self_eq_zero.mp (horth x hx)]
    exact Submodule.zero_mem _
  · intro x y heq
    exact (dotProduct_comm y x).trans heq

private theorem toMatrix'_isSymm_of_dot {F : Module.End ℚ (ι → ℚ)}
    (hF : ∀ x y, x ⬝ᵥ F y = y ⬝ᵥ F x) : (LinearMap.toMatrix' F).IsSymm := by
  ext i j
  simpa [LinearMap.toMatrix'_apply, single_dotProduct] using hF (Pi.single j 1) (Pi.single i 1)

/-- The orthogonal projection `B` onto `U^⊥` for an invariant subspace `U` of a symmetric rational matrix `M`
with `M^2 = κ` and trace zero on `U`. Adapted from `compl_projector` of the proof of `R(B_7, B_11) <= 37`, which
follows `symmetric_trace_bound_of_square44` in tre1d's `BookRamsey611/CleanSpectralObstruction.lean`
(leaps-in-bounds pull request 334). -/
theorem compl_projector (M : Matrix ι ι ℚ) (hM : M.IsSymm) (κ : ℚ)
    (U : Submodule ℚ (ι → ℚ)) (hU : ∀ x ∈ U, M.mulVecLin x ∈ U)
    (hs : ∀ x ∈ U, M.mulVecLin (M.mulVecLin x) = κ • x)
    (ht : LinearMap.trace ℚ U (M.mulVecLin.restrict hU) = 0) :
    ∃ B : Matrix ι ι ℚ, B.IsSymm ∧ B * B = B ∧ M * B = B * M ∧
      B.trace = (Fintype.card ι : ℚ) - Module.finrank ℚ U ∧
      (M * B).trace = M.trace ∧
      (M * M * B).trace = (M * M).trace - κ * Module.finrank ℚ U ∧
      (∀ y, (∀ x ∈ U, x ⬝ᵥ y = 0) → B *ᵥ y = y) ∧ ∀ x ∈ U, B *ᵥ x = 0 := by
  let T := M.mulVecLin
  let U' := dotForm.orthogonal U
  let hc : IsCompl U U' := dotForm_isCompl U
  let P := U.projection U' hc
  let Q := U'.projection U hc.symm
  have hP (x : ι → ℚ) : P x ∈ U := Submodule.projection_apply_mem hc x
  have hQ (x : ι → ℚ) : Q x ∈ U' := Submodule.projection_apply_mem hc.symm x
  have hPQ (x : ι → ℚ) : P x + Q x = x := Submodule.projection_add_projection_eq_self hc x
  have horth (x y : ι → ℚ) : P x ⬝ᵥ Q y = 0 := hQ y _ (hP x)
  have hQU' (x : ι → ℚ) (hx : x ∈ U') : Q x = x :=
    Submodule.projection_apply_of_mem_left hc.symm hx
  have hT (x y : ι → ℚ) : x ⬝ᵥ T y = y ⬝ᵥ T x := hM.dotProduct_mulVec_comm
  have hTU' (x : ι → ℚ) (hx : x ∈ U') : T x ∈ U' := by
    intro y hy
    change y ⬝ᵥ T x = 0
    rw [hT, dotProduct_comm]
    exact hx _ (hU y hy)
  have hcomm (x : ι → ℚ) : Q (T x) = T (Q x) := by
    nth_rw 1 [← hPQ x]
    rw [map_add, map_add, Submodule.projection_apply_of_mem_right hc.symm (hU _ (hP x)),
      zero_add, hQU' _ (hTU' _ (hQ x))]
  have hQs (x y : ι → ℚ) : x ⬝ᵥ Q y = y ⬝ᵥ Q x := by
    calc
      x ⬝ᵥ Q y = Q x ⬝ᵥ Q y := by nth_rw 1 [← hPQ x]; rw [add_dotProduct, horth, zero_add]
      _ = Q y ⬝ᵥ Q x := dotProduct_comm _ _
      _ = y ⬝ᵥ Q x := by nth_rw 2 [← hPQ y]; rw [add_dotProduct, horth, zero_add]
  have hBs : (LinearMap.toMatrix' Q).IsSymm := toMatrix'_isSymm_of_dot hQs
  have hQsq : Q * Q = Q := Submodule.isIdempotentElem_projection hc.symm
  have hMT : LinearMap.toMatrix' T = M := LinearMap.toMatrix'_toLin' M
  have hQT : Q * T = T * Q := LinearMap.ext hcomm
  have htrL (F : Module.End ℚ (ι → ℚ)) :
      (LinearMap.toMatrix' F).trace = LinearMap.trace ℚ (ι → ℚ) F := by
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']
  have hsplit : T * P + T * Q = T := by
    rw [← mul_add, Submodule.projection_add_projection_eq_id hc]
    exact mul_one T
  have htraceP : LinearMap.trace ℚ (ι → ℚ) P = (Module.finrank ℚ U : ℚ) := by
    have hid : IsIdempotentElem P := Submodule.isIdempotentElem_projection hc
    rw [LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr hid)]
    exact congrArg (fun U : Submodule ℚ (ι → ℚ) => (Module.finrank ℚ U : ℚ))
      (Submodule.range_projection hc)
  have htraceTP : LinearMap.trace ℚ (ι → ℚ) (T * P) = 0 := by
    have hcomp : T * P = U.subtype ∘ₗ (T.restrict hU) ∘ₗ U.projectionOnto U' hc := rfl
    rw [hcomp, LinearMap.trace_comp_cycle, Submodule.projectionOnto_comp_subtype]
    exact ht
  have hTTP : T * T * P = κ • P := LinearMap.ext (fun x => hs _ (hP x))
  have hTTQ : T * T * Q = T * T - κ • P := by
    rw [show Q = LinearMap.id - P from Submodule.projection_eq_id_sub_projection hc]
    change T * T * (1 - P) = _
    rw [mul_sub, mul_one, hTTP]
  have htrT : M.trace = LinearMap.trace ℚ (ι → ℚ) T := by rw [← htrL, hMT]
  refine ⟨LinearMap.toMatrix' Q, hBs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_mul, hQsq]
  · rw [← hMT, ← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul, hQT]
  · rw [htrL]
    have he := congrArg (LinearMap.trace ℚ (ι → ℚ)) (Submodule.projection_add_projection_eq_id hc)
    rw [map_add, htraceP, LinearMap.trace_id] at he
    simp only [Module.finrank_fintype_fun_eq_card] at he
    linarith
  · have e1 : M * LinearMap.toMatrix' Q = LinearMap.toMatrix' (T * Q) := by
      rw [LinearMap.toMatrix'_mul, hMT]
    rw [e1, htrL, htrT]
    have he := congrArg (LinearMap.trace ℚ (ι → ℚ)) hsplit
    rwa [map_add, htraceTP, zero_add] at he
  · have e2 : M * M * LinearMap.toMatrix' Q = LinearMap.toMatrix' (T * T * Q) := by
      rw [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, hMT]
    have e3 : (M * M).trace = LinearMap.trace ℚ (ι → ℚ) (T * T) := by
      rw [← htrL, LinearMap.toMatrix'_mul, hMT]
    rw [e2, htrL, hTTQ, map_sub, map_smul, htraceP, smul_eq_mul, e3]
  · intro y hy
    rw [LinearMap.toMatrix'_mulVec]
    exact hQU' y (fun x hx => hy x hx)
  · intro x hx
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_of_mem_right hc.symm hx

end Projector

section TraceBounds
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The Cauchy--Schwarz inequality for the Frobenius inner product. -/
theorem frob_sq_le (X Z : Matrix ι ι ℚ) : (X * Zᵀ).trace ^ 2 ≤ (X * Xᵀ).trace * (Z * Zᵀ).trace := by
  have e : ∀ A C : Matrix ι ι ℚ, (A * Cᵀ).trace = ∑ p : ι × ι, A p.1 p.2 * C p.1 p.2 := by
    intro A C
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
  rw [e, e, e]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι)) (fun p => X p.1 p.2) (fun p => Z p.1 p.2)
  simpa only [pow_two] using h

omit [DecidableEq ι] in
/-- A symmetric idempotent matrix has non-negative trace. -/
theorem proj_trace_nonneg {X : Matrix ι ι ℚ} (hXs : X.IsSymm) (hXX : X * X = X) : 0 ≤ X.trace := by
  have e : X.trace = ∑ p : ι × ι, X p.1 p.2 * X p.1 p.2 := by
    nth_rw 1 [← hXX]
    nth_rw 2 [← hXs.eq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
  rw [e]
  exact Finset.sum_nonneg (fun p _ => mul_self_nonneg _)

omit [DecidableEq ι] in
/-- For a symmetric idempotent `X` and a symmetric `M`: `tr(X M)^2 <= tr(X) tr(X M X M)`. -/
theorem proj_trace_sq {X M : Matrix ι ι ℚ} (hXs : X.IsSymm) (hXX : X * X = X) (hM : M.IsSymm) :
    (X * M).trace ^ 2 ≤ X.trace * (X * M * X * M).trace := by
  have h := frob_sq_le X (X * M * X)
  have t : (X * M * X)ᵀ = X * M * X := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hXs.eq, hM.eq, Matrix.mul_assoc]
  have e1 : (X * (X * M * X)ᵀ).trace = (X * M).trace := by
    rw [t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXX, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hXX]
  have e2 : (X * Xᵀ).trace = X.trace := by rw [hXs.eq, hXX]
  have e3 : (X * M * X * (X * M * X)ᵀ).trace = (X * M * X * M).trace := by
    rw [t]
    have : X * M * X * (X * M * X) = X * M * X * M * X := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X X, hXX]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXX]
  rwa [e1, e2, e3] at h

theorem mat_ext {A C : Matrix ι ι ℚ} (h : ∀ x, A *ᵥ x = C *ᵥ x) : A = C :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa only [Matrix.toLin'_apply] using h x)

/-- The two trace inequalities for a symmetric rational matrix `M` with `M^2 = κ` on the range of a projector
`Q`, `κ` not a square, and a vector `e` with `Q e = 0` and `Q M e = 0`. -/
theorem tight_trace_bounds (M Q : Matrix ι ι ℚ) (hM : M.IsSymm) (hQs : Q.IsSymm) (hQQ : Q * Q = Q)
    (κ : ℚ) (hκ : ¬ IsSquare κ) (hMMQ : M * M * Q = κ • Q)
    (e : ι → ℚ) (ν : ℚ) (hν : e ⬝ᵥ e = ν) (hν0 : ν ≠ 0)
    (hQe : Q *ᵥ e = 0) (hQMe : Q *ᵥ (M *ᵥ e) = 0) :
    ∃ m : ℕ, Even m ∧ Q.trace ≤ m ∧ (m : ℚ) ≤ Fintype.card ι - 1 ∧
      (Q * M).trace ^ 2 ≤
        ((m : ℚ) - Q.trace) * (κ * ((m : ℚ) - Q.trace) - κ * Q.trace + (Q * M * Q * M).trace) ∧
      (M.trace - (e ⬝ᵥ M *ᵥ e) / ν) ^ 2 ≤
        ((Fintype.card ι : ℚ) - 1 - m) *
          ((M * M).trace - κ * m - 2 * ((M *ᵥ e) ⬝ᵥ (M *ᵥ e)) / ν + (e ⬝ᵥ M *ᵥ e) ^ 2 / ν ^ 2) := by
  classical
  -- the invariant subspace V = range Q + M (range Q)
  let V : Submodule ℚ (ι → ℚ) := LinearMap.range Q.mulVecLin ⊔ LinearMap.range (M * Q).mulVecLin
  have hMMMQ : M * M * (M * Q) = κ • (M * Q) := by
    rw [show M * M * (M * Q) = M * (M * M * Q) by simp only [Matrix.mul_assoc], hMMQ, Matrix.mul_smul]
  have memV : ∀ x ∈ V, ∃ a b, x = Q *ᵥ a + (M * Q) *ᵥ b := by
    intro x hx
    obtain ⟨y, ⟨a, rfl⟩, z, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨a, b, rfl⟩
  have inV : ∀ a b, Q *ᵥ a + (M * Q) *ᵥ b ∈ V := fun a b =>
    Submodule.add_mem _ (Submodule.mem_sup_left ⟨a, rfl⟩) (Submodule.mem_sup_right ⟨b, rfl⟩)
  have hV : ∀ x ∈ V, M.mulVecLin x ∈ V := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := memV x hx
    have : M.mulVecLin (Q *ᵥ a + (M * Q) *ᵥ b) = Q *ᵥ (κ • b) + (M * Q) *ᵥ a := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, hMMQ, Matrix.mulVec_smul, Matrix.smul_mulVec, add_comm]
    rw [this]
    exact inV _ _
  have hs : ∀ x ∈ V, M.mulVecLin (M.mulVecLin x) = κ • x := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := memV x hx
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMMQ, hMMMQ, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_add]
  obtain ⟨htr, heven⟩ := quadratic_trace_zero_and_even (M.mulVecLin.restrict hV) hκ
    (fun x => Subtype.ext (hs x.1 x.2))
  obtain ⟨B, hBs, hBB, hMB, hBtr, hMBtr, hMMBtr, hBperp, hBV⟩ := compl_projector M hM κ V hV hs htr
  refine ⟨Module.finrank ℚ V, heven, ?_⟩
  set m : ℚ := (Module.finrank ℚ V : ℚ) with hm
  -- B kills the range of Q and fixes e
  have hBQ : B * Q = 0 := by
    apply mat_ext
    intro x
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact hBV _ (Submodule.mem_sup_left ⟨x, rfl⟩)
  have hQB : Q * B = 0 := by
    have := congrArg Matrix.transpose hBQ
    rwa [Matrix.transpose_mul, hQs.eq, hBs.eq, Matrix.transpose_zero] at this
  have hBe : B *ᵥ e = e := by
    apply hBperp
    intro x hx
    obtain ⟨a, b, rfl⟩ := memV x hx
    have h1 : (Q *ᵥ a) ⬝ᵥ e = 0 := by
      rw [dotProduct_comm, hQs.dotProduct_mulVec_comm, hQe, dotProduct_zero]
    have h2 : ((M * Q) *ᵥ b) ⬝ᵥ e = 0 := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, hM.dotProduct_mulVec_comm, dotProduct_comm,
        hQs.dotProduct_mulVec_comm, hQMe, dotProduct_zero]
    rw [add_dotProduct, h1, h2, add_zero]
  have hBM : B * M = M * B := hMB.symm
  -- trace facts
  have tQMM : (Q * M * M).trace = κ * Q.trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, hMMQ, Matrix.trace_smul, smul_eq_mul]
  have tMQM : (M * Q * M).trace = κ * Q.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMMQ, Matrix.trace_smul, smul_eq_mul]
  have tBMM : (B * M * M).trace = (M * M).trace - κ * m := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, hMMBtr]
  have tMBM : (M * B * M).trace = (M * M).trace - κ * m := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMMBtr]
  have tBM : (B * M).trace = M.trace := by rw [Matrix.trace_mul_comm, hMBtr]
  have tBMBM : (B * M * B * M).trace = (M * M).trace - κ * m := by
    rw [show B * M * B * M = B * M * M by
      rw [Matrix.mul_assoc B M B, hMB, ← Matrix.mul_assoc, hBB]]
    exact tBMM
  have zBMQM : B * M * Q * M = 0 := by
    rw [hBM, Matrix.mul_assoc M B Q, hBQ, Matrix.mul_zero, Matrix.zero_mul]
  have zQMBM : Q * M * B * M = 0 := by
    rw [Matrix.mul_assoc Q M B, hMB, ← Matrix.mul_assoc, hQB, Matrix.zero_mul, Matrix.zero_mul]
  -- the projector X = 1 - B - Q onto the part of V orthogonal to the range of Q
  let X : Matrix ι ι ℚ := 1 - B - Q
  have hXs : X.IsSymm := by
    change (1 - B - Q)ᵀ = 1 - B - Q
    rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one, hBs.eq, hQs.eq]
  have hXX : X * X = X := by
    change (1 - B - Q) * (1 - B - Q) = 1 - B - Q
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hBB, hQQ, hBQ, hQB]
    abel
  have tX : X.trace = m - Q.trace := by
    change (1 - B - Q).trace = _
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, hBtr]
    ring
  have tXM : (X * M).trace = - (Q * M).trace := by
    change ((1 - B - Q) * M).trace = _
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub, tBM]
    ring
  have tXMXM : (X * M * X * M).trace = κ * (m - Q.trace) - κ * Q.trace + (Q * M * Q * M).trace := by
    have ex : X * M * X * M = M * M - M * B * M - M * Q * M - (B * M * M - B * M * B * M - B * M * Q * M) -
        (Q * M * M - Q * M * B * M - Q * M * Q * M) := by
      change (1 - B - Q) * M * (1 - B - Q) * M = _
      noncomm_ring
    rw [ex, zBMQM, zQMBM]
    simp only [Matrix.trace_sub, Matrix.trace_zero, tQMM, tMQM, tBMM, tMBM, tBMBM]
    ring
  have I := proj_trace_sq hXs hXX hM
  rw [tX, tXM, tXMXM, neg_sq] at I
  have nX := proj_trace_nonneg hXs hXX
  rw [tX] at nX
  -- the projector Y = B - e e^T / ν onto the complement of V + span e
  let Pe : Matrix ι ι ℚ := ν⁻¹ • vecMulVec e e
  have hPes : Pe.IsSymm := by
    change (ν⁻¹ • vecMulVec e e)ᵀ = ν⁻¹ • vecMulVec e e
    rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  have hBPe : B * Pe = Pe := by
    change B * (ν⁻¹ • vecMulVec e e) = ν⁻¹ • vecMulVec e e
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hBe]
  have hPeB : Pe * B = Pe := by
    have := congrArg Matrix.transpose hBPe
    rwa [Matrix.transpose_mul, hBs.eq, hPes.eq] at this
  have hPev : ∀ x : ι → ℚ, Pe *ᵥ x = ((e ⬝ᵥ x) / ν) • e := by
    intro x
    change (ν⁻¹ • vecMulVec e e) *ᵥ x = _
    rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have hPePe : Pe * Pe = Pe := by
    apply mat_ext
    intro x
    rw [← Matrix.mulVec_mulVec, hPev, hPev, dotProduct_smul, hν, smul_eq_mul]
    congr 1
    field_simp
  have tPe : ∀ A : Matrix ι ι ℚ, (Pe * A).trace = (e ⬝ᵥ A *ᵥ e) / ν := by
    intro A
    change ((ν⁻¹ • vecMulVec e e) * A).trace = _
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, smul_eq_mul,
      Matrix.dotProduct_mulVec, dotProduct_comm e (e ᵥ* A)]
    ring
  let Y : Matrix ι ι ℚ := B - Pe
  have hYs : Y.IsSymm := by
    change (B - Pe)ᵀ = B - Pe
    rw [Matrix.transpose_sub, hBs.eq, hPes.eq]
  have hYY : Y * Y = Y := by
    change (B - Pe) * (B - Pe) = B - Pe
    simp only [Matrix.sub_mul, Matrix.mul_sub, hBB, hBPe, hPeB, hPePe]
    abel
  have tY : Y.trace = (Fintype.card ι : ℚ) - 1 - m := by
    change (B - Pe).trace = _
    rw [Matrix.trace_sub, hBtr]
    have : Pe.trace = 1 := by
      have h1 := tPe 1
      rw [Matrix.mul_one, Matrix.one_mulVec, hν, div_self hν0] at h1
      exact h1
    rw [this]
    ring
  have tYM : (Y * M).trace = M.trace - (e ⬝ᵥ M *ᵥ e) / ν := by
    change ((B - Pe) * M).trace = _
    rw [Matrix.sub_mul, Matrix.trace_sub, tBM, tPe]
  have tYMYM : (Y * M * Y * M).trace =
      (M * M).trace - κ * m - 2 * ((M *ᵥ e) ⬝ᵥ (M *ᵥ e)) / ν + (e ⬝ᵥ M *ᵥ e) ^ 2 / ν ^ 2 := by
    have ex : Y * M * Y * M = B * M * B * M - B * M * Pe * M - (Pe * M * B * M - Pe * M * Pe * M) := by
      change (B - Pe) * M * (B - Pe) * M = _
      noncomm_ring
    have sym : e ⬝ᵥ (M * M) *ᵥ e = (M *ᵥ e) ⬝ᵥ (M *ᵥ e) := by
      rw [← Matrix.mulVec_mulVec, hM.dotProduct_mulVec_comm]
    have t1 : (B * M * Pe * M).trace = ((M *ᵥ e) ⬝ᵥ (M *ᵥ e)) / ν := by
      have a1 : B * M * Pe * M = M * (Pe * M) := by
        rw [hBM, Matrix.mul_assoc M B Pe, hBPe, Matrix.mul_assoc]
      rw [a1, Matrix.trace_mul_comm, Matrix.mul_assoc, tPe, sym]
    have t2 : (Pe * M * B * M).trace = ((M *ᵥ e) ⬝ᵥ (M *ᵥ e)) / ν := by
      have a2 : Pe * M * B * M = Pe * (M * M) := by
        rw [Matrix.mul_assoc Pe M B, hMB, ← Matrix.mul_assoc Pe B M, hPeB, Matrix.mul_assoc]
      rw [a2, tPe, sym]
    have t3 : (Pe * M * Pe * M).trace = (e ⬝ᵥ M *ᵥ e) ^ 2 / ν ^ 2 := by
      have a3 : Pe * M * Pe * M = Pe * (M * Pe * M) := by simp only [Matrix.mul_assoc]
      rw [a3, tPe, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPev, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [ex]
    simp only [Matrix.trace_sub, tBMBM, t1, t2, t3]
    ring
  have II := proj_trace_sq hYs hYY hM
  rw [tY, tYM, tYMYM] at II
  have nY := proj_trace_nonneg hYs hYY
  rw [tY] at nY
  exact ⟨by linarith, by linarith, I, II⟩

end TraceBounds

/-! ## The projector onto the sum-zero vectors on a set -/

section TightProjector
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι)

/-- The indicator vector of `T`. -/
def indV : ι → ℚ := fun i => if i ∈ T then 1 else 0

/-- The orthogonal projector onto the vectors supported on `T` with coordinate sum zero. -/
def projT : Matrix ι ι ℚ := diagonal (indV T) - (#T : ℚ)⁻¹ • vecMulVec (indV T) (indV T)

omit [Fintype ι] in
theorem indV_mul (i : ι) : indV T i * indV T i = indV T i := by unfold indV; split_ifs <;> simp

theorem indV_sum : ∑ i, indV T i = #T := by simp [indV]

theorem indV_dot : indV T ⬝ᵥ indV T = #T := by
  simp only [dotProduct, indV_mul, indV_sum]

omit [Fintype ι] in
theorem projT_symm : (projT T).IsSymm := by
  unfold projT Matrix.IsSymm
  rw [transpose_sub, diagonal_transpose, transpose_smul, transpose_vecMulVec]

theorem projT_mulVec (x : ι → ℚ) (i : ι) :
    (projT T *ᵥ x) i = indV T i * x i - (indV T ⬝ᵥ x) / #T * indV T i := by
  unfold projT
  rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec]
  simp only [Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    smul_eq_mul]
  ring

/-- The image of `projT` has coordinate sum zero. -/
theorem projT_sum (ht : 0 < #T) (x : ι → ℚ) : ∑ i, (projT T *ᵥ x) i = 0 := by
  have t0 : (#T : ℚ) ≠ 0 := by positivity
  simp only [projT_mulVec, sum_sub_distrib, ← mul_sum, indV_sum]
  rw [div_mul_cancel₀ _ t0]
  simp [dotProduct]

/-- The image of `projT` is supported on `T`. -/
theorem projT_supp (x : ι → ℚ) {i : ι} (hi : i ∉ T) : (projT T *ᵥ x) i = 0 := by
  rw [projT_mulVec]; simp [indV, hi]

theorem projT_idem (ht : 0 < #T) : projT T * projT T = projT T := by
  have t0 : (#T : ℚ) ≠ 0 := by positivity
  apply mat_ext
  intro x
  ext i
  have h0 : indV T ⬝ᵥ (projT T *ᵥ x) = 0 := by
    simp only [dotProduct, projT_mulVec]
    have e : ∀ k, indV T k * (indV T k * x k - (∑ j, indV T j * x j) / #T * indV T k) =
        indV T k * x k - (∑ j, indV T j * x j) / #T * indV T k := by
      intro k
      linear_combination (x k - (∑ j, indV T j * x j) / #T) * indV_mul T k
    simp only [e, sum_sub_distrib, ← mul_sum, indV_sum]
    rw [div_mul_cancel₀ _ t0, sub_self]
  rw [← mulVec_mulVec, projT_mulVec, h0, projT_mulVec]
  linear_combination (x i - (indV T ⬝ᵥ x) / #T) * indV_mul T i

theorem projT_trace (ht : 0 < #T) : (projT T).trace = (#T : ℚ) - 1 := by
  have t0 : (#T : ℚ) ≠ 0 := by positivity
  unfold projT
  rw [trace_sub, trace_diagonal, trace_smul, trace_vecMulVec, indV_dot, indV_sum, smul_eq_mul,
    inv_mul_cancel₀ t0]

theorem projT_trace_mul (M : Matrix ι ι ℚ) :
    (projT T * M).trace = ∑ i, indV T i * M i i - (indV T ⬝ᵥ M *ᵥ indV T) / #T := by
  unfold projT
  rw [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, vecMulVec_mul, trace_vecMulVec, smul_eq_mul,
    dotProduct_comm (indV T) (indV T ᵥ* M), ← dotProduct_mulVec]
  have e : (diagonal (indV T) * M).trace = ∑ i, indV T i * M i i := by
    simp only [Matrix.trace, Matrix.diag, diagonal_mul]
  rw [e]
  ring

omit [DecidableEq ι] in
theorem trace_quad_expand (D J M : Matrix ι ι ℚ) (s : ℚ) :
    ((D - s • J) * M * (D - s • J) * M).trace =
      (D * M * D * M).trace - s * (D * M * J * M).trace - s * (J * M * D * M).trace +
        s ^ 2 * (J * M * J * M).trace := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
    smul_eq_mul]
  ring

/-- An upper bound for the squared Frobenius norm of the compression of a symmetric `M` to the sum-zero
vectors on `T`. -/
theorem projT_trace_quad (M : Matrix ι ι ℚ) (hM : M.IsSymm) (ht : 0 < #T) :
    (projT T * M * projT T * M).trace ≤
      ∑ i, ∑ k, indV T i * indV T k * M i k ^ 2 - (indV T ⬝ᵥ M *ᵥ indV T) ^ 2 / (#T : ℚ) ^ 2 := by
  have t0 : (0 : ℚ) < #T := by positivity
  set j := indV T with hj
  set r := M *ᵥ j with hr
  have hvm : j ᵥ* M = r := by rw [hr, ← mulVec_transpose, hM.eq]
  have e1 : (vecMulVec j j * M * vecMulVec j j * M).trace = (j ⬝ᵥ r) ^ 2 := by
    rw [Matrix.mul_assoc (vecMulVec j j * M), vecMulVec_mul, hvm, vecMulVec_mul_vecMulVec, trace_vecMulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_comm r j]
    ring
  have e2 : (diagonal j * M * vecMulVec j j * M).trace = ∑ i, j i * r i ^ 2 := by
    rw [Matrix.mul_assoc (diagonal j), mul_vecMulVec, mul_vecMulVec, vecMulVec_mul, hvm, trace_vecMulVec]
    simp only [dotProduct, mulVec_diagonal]
    apply sum_congr rfl; intro i _; ring
  have e3 : (vecMulVec j j * M * diagonal j * M).trace = ∑ i, j i * r i ^ 2 := by
    rw [Matrix.mul_assoc (vecMulVec j j * M), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    exact e2
  have e4 : (diagonal j * M * diagonal j * M).trace = ∑ i, ∑ k, j i * j k * M i k ^ 2 := by
    rw [Matrix.mul_assoc (diagonal j * M)]
    simp only [Matrix.trace, Matrix.diag]
    apply sum_congr rfl; intro i _
    rw [Matrix.mul_apply]
    apply sum_congr rfl; intro k _
    have := congrFun (congrFun hM.eq i) k
    rw [Matrix.transpose_apply] at this
    rw [diagonal_mul, diagonal_mul, this]; ring
  have cs : (j ⬝ᵥ r) ^ 2 ≤ (#T : ℚ) * ∑ i, j i * r i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun i => j i) (fun i => j i * r i)
    have a1 : ∑ i, j i * (j i * r i) = j ⬝ᵥ r := by
      simp only [dotProduct]; apply sum_congr rfl; intro i _
      linear_combination r i * indV_mul T i
    have a2 : ∑ i, j i ^ 2 = (#T : ℚ) := by
      rw [← indV_sum T]; apply sum_congr rfl; intro i _
      linear_combination indV_mul T i
    have a3 : ∑ i, (j i * r i) ^ 2 = ∑ i, j i * r i ^ 2 := by
      apply sum_congr rfl; intro i _
      linear_combination r i ^ 2 * indV_mul T i
    rwa [a1, a2, a3] at h
  have ex := trace_quad_expand (diagonal j) (vecMulVec j j) M (#T : ℚ)⁻¹
  change (projT T * M * projT T * M).trace = _ at ex
  rw [ex, e1, e2, e3, e4]
  have t1 : (#T : ℚ)⁻¹ * (#T : ℚ) = 1 := inv_mul_cancel₀ (ne_of_gt t0)
  have key : (#T : ℚ)⁻¹ ^ 2 * (j ⬝ᵥ r) ^ 2 ≤ (#T : ℚ)⁻¹ * ∑ i, j i * r i ^ 2 := by
    have := mul_le_mul_of_nonneg_left cs (by positivity : (0 : ℚ) ≤ (#T : ℚ)⁻¹ ^ 2)
    calc (#T : ℚ)⁻¹ ^ 2 * (j ⬝ᵥ r) ^ 2 ≤ (#T : ℚ)⁻¹ ^ 2 * ((#T : ℚ) * ∑ i, j i * r i ^ 2) := this
      _ = (#T : ℚ)⁻¹ * ((#T : ℚ)⁻¹ * (#T : ℚ)) * ∑ i, j i * r i ^ 2 := by ring
      _ = (#T : ℚ)⁻¹ * ∑ i, j i * r i ^ 2 := by rw [t1, mul_one]
  have e5 : (j ⬝ᵥ r) ^ 2 / (#T : ℚ) ^ 2 = (#T : ℚ)⁻¹ ^ 2 * (j ⬝ᵥ r) ^ 2 := by
    rw [inv_pow]; field_simp
  rw [e5]
  linarith

end TightProjector

end LeapsInBounds.Proofs.BookRamseyGen
