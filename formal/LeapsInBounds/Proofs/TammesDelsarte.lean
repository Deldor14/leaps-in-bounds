module

public import LeapsInBounds.Statements.Tammes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Delsarte's linear programming bound for kissing numbers

This module proves Delsarte's LP upper bound for the kissing number `τ(n)` in
every dimension `n ≥ 2` using purely finite-dimensional algebra on symmetric
traceless `k`-tensors `(Fin k → Fin n) → ℝ`.

For each `k`, we construct the monic Gegenbauer polynomial `gegenbauerPoly n k`
and the corresponding symmetric traceless tensor `gegenbauerTensor x k` such
that for unit vectors `x, y ∈ ℝⁿ`:
  `tensorInner (gegenbauerTensor x k) (gegenbauerTensor y k) = (k!)^2 * gegenbauerPoly n k ⟪x, y⟫`.
This immediately implies positive definiteness:
  `0 ≤ ∑ i, ∑ j, gegenbauerPoly n k ⟪x i, x j⟫`,
from which Delsarte's LP bound follows in a few lines.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.TammesDelsarte

open scoped BigOperators
open RealInnerProductSpace

/-- Kronecker delta as a real number. -/
def kdelta {n : ℕ} (a b : Fin n) : ℝ :=
  if a = b then 1 else 0

@[simp] lemma kdelta_self {n : ℕ} (a : Fin n) : kdelta a a = 1 := by
  simp [kdelta]

lemma kdelta_comm {n : ℕ} (a b : Fin n) : kdelta a b = kdelta b a := by
  by_cases h : a = b <;> simp [kdelta, h, eq_comm]

lemma sum_kdelta_mul {n : ℕ} (b : Fin n) (f : Fin n → ℝ) :
    ∑ a : Fin n, kdelta a b * f a = f b := by
  simp [kdelta]

lemma sum_kdelta_kdelta {n : ℕ} (b c : Fin n) :
    ∑ a : Fin n, kdelta a b * kdelta a c = kdelta b c := by
  simpa [kdelta] using sum_kdelta_mul b (fun a => kdelta a c)

/-- Basic `(k, j)`-tensor: `j` Kronecker delta pairs on `(2r, 2r+1)` and
`k - 2j` copies of `x` on the remaining indices `2j, ..., k - 1`. -/
def basicTensor {n : ℕ} (x : Fin n → ℝ) (k j : ℕ) (h : 2 * j ≤ k)
    (I : Fin k → Fin n) : ℝ :=
  (∏ r : Fin j, kdelta (I ⟨2 * r.1, by omega⟩) (I ⟨2 * r.1 + 1, by omega⟩)) *
  (∏ s : Fin (k - 2 * j), x (I ⟨2 * j + s.1, by omega⟩))

/-- Rank-1 `k`-tensor `x^⊗k`. -/
def rankOne {n k : ℕ} (y : Fin n → ℝ) (I : Fin k → Fin n) : ℝ :=
  ∏ r : Fin k, y (I r)

lemma rankOne_comp {n k : ℕ} (y : Fin n → ℝ) (I : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    rankOne y (I ∘ σ) = rankOne y I := by
  unfold rankOne
  exact Equiv.prod_comp σ (fun r => y (I r))

/-- Unnormalized symmetrization of a `k`-tensor. -/
def sym0 {n k : ℕ} (T : (Fin k → Fin n) → ℝ) (I : Fin k → Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin k), T (I ∘ σ)

lemma sym0_comp {n k : ℕ} (T : (Fin k → Fin n) → ℝ) (I : Fin k → Fin n)
    (τ : Equiv.Perm (Fin k)) : sym0 T (I ∘ τ) = sym0 T I := by
  unfold sym0
  have h : (fun σ : Equiv.Perm (Fin k) => T ((I ∘ τ) ∘ σ)) =
      (fun σ : Equiv.Perm (Fin k) => T (I ∘ ⇑(τ * σ))) := by
    ext σ; rfl
  rw [h]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => T (I ∘ σ))

/-- Standard Euclidean inner product on `k`-tensors. -/
def tensorInner {n k : ℕ} (A B : (Fin k → Fin n) → ℝ) : ℝ :=
  ∑ I : Fin k → Fin n, A I * B I

lemma tensorInner_comm {n k : ℕ} (A B : (Fin k → Fin n) → ℝ) :
    tensorInner A B = tensorInner B A := by
  unfold tensorInner
  congr 1; ext I; ring

lemma tensorInner_self_nonneg {n k : ℕ} (A : (Fin k → Fin n) → ℝ) :
    0 ≤ tensorInner A A := by
  unfold tensorInner
  exact Finset.sum_nonneg (fun I _ => mul_self_nonneg (A I))

lemma tensorInner_sum_left {n k : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → (Fin k → Fin n) → ℝ) (B : (Fin k → Fin n) → ℝ) :
    tensorInner (fun I => ∑ i ∈ s, A i I) B = ∑ i ∈ s, tensorInner (A i) B := by
  unfold tensorInner
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

lemma tensorInner_sum_right {n k : ℕ} {ι : Type*} (s : Finset ι)
    (A : (Fin k → Fin n) → ℝ) (B : ι → (Fin k → Fin n) → ℝ) :
    tensorInner A (fun I => ∑ i ∈ s, B i I) = ∑ i ∈ s, tensorInner A (B i) := by
  rw [tensorInner_comm, tensorInner_sum_left]
  congr 1; ext i; exact tensorInner_comm _ _

lemma tensorInner_smul_left {n k : ℕ} (c : ℝ) (A B : (Fin k → Fin n) → ℝ) :
    tensorInner (fun I => c * A I) B = c * tensorInner A B := by
  unfold tensorInner
  rw [Finset.mul_sum]
  congr 1; ext I; ring

lemma tensorInner_smul_right {n k : ℕ} (c : ℝ) (A B : (Fin k → Fin n) → ℝ) :
    tensorInner A (fun I => c * B I) = c * tensorInner A B := by
  rw [tensorInner_comm, tensorInner_smul_left, tensorInner_comm]

lemma tensorInner_sym0_left {n k : ℕ} (A B : (Fin k → Fin n) → ℝ)
    (hB : ∀ (I : Fin k → Fin n) (σ : Equiv.Perm (Fin k)), B (I ∘ σ) = B I) :
    tensorInner (sym0 A) B = (Nat.factorial k : ℝ) * tensorInner A B := by
  unfold tensorInner sym0
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (∑ I : Fin k → Fin n, A (I ∘ σ) * B I) = ∑ I : Fin k → Fin n, A I * B I := by
    intro σ
    let e : (Fin k → Fin n) ≃ (Fin k → Fin n) := Equiv.arrowCongr σ (Equiv.refl (Fin n))
    rw [← Equiv.sum_comp e.symm (fun I => A I * B I)]
    congr 1; ext I
    change A (I ∘ σ) * B I = A (I ∘ σ) * B (I ∘ σ)
    rw [hB I σ]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- Equivalence splitting `Fin k` into `j` pairs and `k - 2j` singletons. -/
def splitPairEquiv (k j : ℕ) (h : 2 * j ≤ k) :
    (Fin j × Fin 2) ⊕ Fin (k - 2 * j) ≃ Fin k where
  toFun
    | Sum.inl (r, ⟨0, _⟩) => ⟨2 * r.1, by omega⟩
    | Sum.inl (r, ⟨1, _⟩) => ⟨2 * r.1 + 1, by omega⟩
    | Sum.inr s => ⟨2 * j + s.1, by omega⟩
  invFun i :=
    if hi : i.1 < 2 * j then
      Sum.inl (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
    else
      Sum.inr ⟨i.1 - 2 * j, by omega⟩
  left_inv x := by
    rcases x with ⟨r, ⟨c, hc⟩⟩ | s
    · match c, hc with
      | 0, _ =>
        have hlt : 2 * r.1 < 2 * j := by omega
        simp [hlt]
      | 1, _ =>
        have hlt : 2 * r.1 + 1 < 2 * j := by omega
        have hd : (2 * r.1 + 1) / 2 = r.1 := by omega
        have hm : (2 * r.1 + 1) % 2 = 1 := by omega
        simp [hlt, hd, hm]
    · have hge : ¬ (2 * j + s.1 < 2 * j) := by omega
      simp [hge]
  right_inv i := by
    by_cases hi : i.1 < 2 * j
    · simp only [hi, ↓reduceDIte]
      have hm : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
      rcases hm with h0 | h1
      · simp [h0]; apply Fin.ext; dsimp; omega
      · simp [h1]; apply Fin.ext; dsimp; omega
    · simp only [hi, ↓reduceDIte]
      apply Fin.ext; dsimp; omega

lemma tensorInner_basicTensor_rankOne {n k j : ℕ} (x y : Fin n → ℝ) (h : 2 * j ≤ k) :
    tensorInner (basicTensor x k j h) (rankOne y) =
      (∑ a : Fin n, y a ^ 2) ^ j * (∑ a : Fin n, x a * y a) ^ (k - 2 * j) := by
  unfold tensorInner basicTensor rankOne
  let e : ((Fin j → Fin n × Fin n) × (Fin (k - 2 * j) → Fin n)) ≃ (Fin k → Fin n) :=
    { toFun := fun ⟨p, q⟩ i =>
        match (splitPairEquiv k j h).symm i with
        | Sum.inl (r, ⟨0, _⟩) => (p r).1
        | Sum.inl (r, ⟨1, _⟩) => (p r).2
        | Sum.inr s => q s
      invFun := fun I =>
        (fun r => (I ⟨2 * r.1, by omega⟩, I ⟨2 * r.1 + 1, by omega⟩),
         fun s => I ⟨2 * j + s.1, by omega⟩)
      left_inv := fun ⟨p, q⟩ => by
        ext r
        · have h1 : (splitPairEquiv k j h).symm ⟨2 * r.1, by omega⟩ = Sum.inl (r, ⟨0, by omega⟩) :=
            (splitPairEquiv k j h).symm_apply_eq.mpr rfl
          simp [h1]
        · have h2 : (splitPairEquiv k j h).symm ⟨2 * r.1 + 1, by omega⟩ = Sum.inl (r, ⟨1, by omega⟩) :=
            (splitPairEquiv k j h).symm_apply_eq.mpr rfl
          simp [h2]
        · have h3 : (splitPairEquiv k j h).symm ⟨2 * j + r.1, by omega⟩ = Sum.inr r :=
            (splitPairEquiv k j h).symm_apply_eq.mpr rfl
          simp [h3]
      right_inv := fun I => by
        funext i
        dsimp only
        cases hsp : (splitPairEquiv k j h).symm i with
        | inl rc =>
          rcases rc with ⟨r, ⟨c, hc⟩⟩
          have hi : i = splitPairEquiv k j h (Sum.inl (r, ⟨c, hc⟩)) :=
            (splitPairEquiv k j h).symm_apply_eq.mp hsp
          match c, hc with
          | 0, _ => rw [hi]; rfl
          | 1, _ => rw [hi]; rfl
        | inr s =>
          have hi : i = splitPairEquiv k j h (Sum.inr s) :=
            (splitPairEquiv k j h).symm_apply_eq.mp hsp
          rw [hi]; rfl }
  rw [← Equiv.sum_comp e]
  have hprod : ∀ pq : (Fin j → Fin n × Fin n) × (Fin (k - 2 * j) → Fin n),
      (∏ r : Fin j, kdelta (e pq ⟨2 * r.1, by omega⟩) (e pq ⟨2 * r.1 + 1, by omega⟩)) *
      (∏ s : Fin (k - 2 * j), x (e pq ⟨2 * j + s.1, by omega⟩)) *
      (∏ r : Fin k, y (e pq r)) =
      (∏ r : Fin j, kdelta (pq.1 r).1 (pq.1 r).2 * y (pq.1 r).1 * y (pq.1 r).2) *
      (∏ s : Fin (k - 2 * j), x (pq.2 s) * y (pq.2 s)) := by
    rintro ⟨p, q⟩
    have h1 : ∀ r : Fin j, e (p, q) ⟨2 * r.1, by omega⟩ = (p r).1 := fun r => by
      have hs : (splitPairEquiv k j h).symm ⟨2 * r.1, by omega⟩ = Sum.inl (r, ⟨0, by omega⟩) :=
        (splitPairEquiv k j h).symm_apply_eq.mpr rfl
      simp [e, hs]
    have h2 : ∀ r : Fin j, e (p, q) ⟨2 * r.1 + 1, by omega⟩ = (p r).2 := fun r => by
      have hs : (splitPairEquiv k j h).symm ⟨2 * r.1 + 1, by omega⟩ = Sum.inl (r, ⟨1, by omega⟩) :=
        (splitPairEquiv k j h).symm_apply_eq.mpr rfl
      simp [e, hs]
    have h3 : ∀ s : Fin (k - 2 * j), e (p, q) ⟨2 * j + s.1, by omega⟩ = q s := fun s => by
      have hs : (splitPairEquiv k j h).symm ⟨2 * j + s.1, by omega⟩ = Sum.inr s :=
        (splitPairEquiv k j h).symm_apply_eq.mpr rfl
      simp [e, hs]
    have hy : (∏ r : Fin k, y (e (p, q) r)) =
        (∏ r : Fin j, y (p r).1 * y (p r).2) * (∏ s : Fin (k - 2 * j), y (q s)) := by
      rw [← Equiv.prod_comp (splitPairEquiv k j h)]
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
      congr 1
      · congr 1; ext r
        rw [Fin.prod_univ_two]
        simp [splitPairEquiv, h1, h2]
      · congr 1; ext s
        simp [splitPairEquiv, h3]
    simp_rw [h1, h2, h3, hy]
    have ha : (∏ r : Fin j, kdelta (p r).1 (p r).2) * (∏ r : Fin j, y (p r).1 * y (p r).2) =
        ∏ r : Fin j, kdelta (p r).1 (p r).2 * y (p r).1 * y (p r).2 := by
      rw [← Finset.prod_mul_distrib]
      congr 1; ext r; ring
    have hb : (∏ s : Fin (k - 2 * j), x (q s)) * (∏ s : Fin (k - 2 * j), y (q s)) =
        ∏ s : Fin (k - 2 * j), x (q s) * y (q s) := by
      rw [← Finset.prod_mul_distrib]
    calc ((∏ r : Fin j, kdelta (p r).1 (p r).2) * ∏ s : Fin (k - 2 * j), x (q s)) *
            ((∏ r : Fin j, y (p r).1 * y (p r).2) * ∏ s : Fin (k - 2 * j), y (q s))
        = ((∏ r : Fin j, kdelta (p r).1 (p r).2) * ∏ r : Fin j, y (p r).1 * y (p r).2) *
          ((∏ s : Fin (k - 2 * j), x (q s)) * ∏ s : Fin (k - 2 * j), y (q s)) := by ring
      _ = (∏ r : Fin j, kdelta (p r).1 (p r).2 * y (p r).1 * y (p r).2) *
          ∏ s : Fin (k - 2 * j), x (q s) * y (q s) := by rw [ha, hb]
  simp_rw [hprod]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  congr 1
  · rw [← Fintype.prod_sum (fun (_ : Fin j) (ab : Fin n × Fin n) =>
        kdelta ab.1 ab.2 * y ab.1 * y ab.2)]
    have hpair : (∑ ab : Fin n × Fin n, kdelta ab.1 ab.2 * y ab.1 * y ab.2) =
        ∑ a : Fin n, y a ^ 2 := by
      rw [Fintype.sum_prod_type]
      congr 1; ext a
      simp [kdelta, sq]
    simp [hpair]
  · rw [← Fintype.prod_sum (fun (_ : Fin (k - 2 * j)) (a : Fin n) => x a * y a)]
    simp

/-- Prepend two coordinates `a, b` to a `k`-tuple `J`. -/
def ins {n k : ℕ} (a b : Fin n) (J : Fin k → Fin n) : Fin (k + 2) → Fin n :=
  fun i =>
    if h0 : i.1 = 0 then a
    else if h1 : i.1 = 1 then b
    else J ⟨i.1 - 2, by omega⟩

@[simp] lemma ins_zero {n k : ℕ} (a b : Fin n) (J : Fin k → Fin n) :
    ins a b J 0 = a := by simp [ins]

@[simp] lemma ins_one {n k : ℕ} (a b : Fin n) (J : Fin k → Fin n) :
    ins a b J 1 = b := by simp [ins]

@[simp] lemma ins_mk_zero {n k : ℕ} (a b : Fin n) (J : Fin k → Fin n) :
    ins a b J ⟨0, by omega⟩ = a := by simp [ins]

@[simp] lemma ins_mk_one {n k : ℕ} (a b : Fin n) (J : Fin k → Fin n) :
    ins a b J ⟨1, by omega⟩ = b := by simp [ins]

@[simp] lemma ins_mk_ge {n k : ℕ} (a b : Fin n) (J : Fin k → Fin n)
    (m : ℕ) (hm : m < k + 2) (hge : 2 ≤ m) :
    ins a b J ⟨m, hm⟩ = J ⟨m - 2, by omega⟩ := by
  unfold ins
  have h0 : m ≠ 0 := by omega
  have h1 : m ≠ 1 := by omega
  simp [h0, h1]

/-- Equivalence between `(Fin n × Fin n) × (Fin k → Fin n)` and `Fin (k + 2) → Fin n`. -/
def insEquiv (n k : ℕ) : (Fin n × Fin n) × (Fin k → Fin n) ≃ (Fin (k + 2) → Fin n) where
  toFun := fun ⟨⟨a, b⟩, J⟩ => ins a b J
  invFun := fun I => ((I 0, I 1), fun r => I ⟨r.1 + 2, by omega⟩)
  left_inv := fun ⟨⟨a, b⟩, J⟩ => by
    ext
    · simp
    · simp
    · simp
  right_inv := fun I => by
    funext i
    dsimp only [ins]
    split_ifs with h0 h1
    · congr 1; exact Fin.ext h0.symm
    · congr 1; exact Fin.ext h1.symm
    · congr 1; exact Fin.ext (by dsimp; omega)

/-- A symmetric traceless tensor is orthogonal to `sym0 (basicTensor x (k+2) j h)`
whenever `1 ≤ j`. -/
lemma tensorInner_traceless_sym0_basicTensor {n k j : ℕ}
    (A : (Fin (k + 2) → Fin n) → ℝ)
    (hAsym : ∀ (I : Fin (k + 2) → Fin n) (σ : Equiv.Perm (Fin (k + 2))), A (I ∘ σ) = A I)
    (hAtr : ∀ J : Fin k → Fin n, ∑ a : Fin n, A (ins a a J) = 0)
    (x : Fin n → ℝ) (hj : 1 ≤ j) (h : 2 * j ≤ k + 2) :
    tensorInner A (sym0 (basicTensor x (k + 2) j h)) = 0 := by
  rw [tensorInner_comm, tensorInner_sym0_left _ _ hAsym]
  suffices h0 : tensorInner (basicTensor x (k + 2) j h) A = 0 by
    rw [h0, mul_zero]
  unfold tensorInner
  rw [← Equiv.sum_comp (insEquiv n k)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro J _
  rw [Fintype.sum_prod_type]
  dsimp only [insEquiv, Equiv.coe_fn_mk]
  let rest : ℝ :=
    (∏ r : Fin (j - 1),
      kdelta (J ⟨2 * r.1, by omega⟩) (J ⟨2 * r.1 + 1, by omega⟩)) *
    (∏ s : Fin (k + 2 - 2 * j), x (J ⟨2 * j - 2 + s.1, by omega⟩))
  have hfac : ∀ a b : Fin n,
      basicTensor x (k + 2) j h (ins a b J) = kdelta a b * rest := by
    intro a b
    unfold basicTensor rest
    have hprod1 : (∏ r : Fin j, kdelta (ins a b J ⟨2 * r.1, by omega⟩)
        (ins a b J ⟨2 * r.1 + 1, by omega⟩)) =
        kdelta a b * ∏ r : Fin (j - 1),
          kdelta (J ⟨2 * r.1, by omega⟩) (J ⟨2 * r.1 + 1, by omega⟩) := by
      let e : Fin j ≃ Option (Fin (j - 1)) :=
        { toFun := fun r => if hr : r.1 = 0 then none else some ⟨r.1 - 1, by omega⟩
          invFun := fun o => match o with
            | none => ⟨0, by omega⟩
            | some r => ⟨r.1 + 1, by omega⟩
          left_inv := fun r => by
            by_cases hr : r.1 = 0
            · simp [hr]; exact Fin.ext hr.symm
            · simp [hr]; exact Fin.ext (by dsimp; omega)
          right_inv := fun o => by
            cases o with
            | none => simp
            | some r => simp }
      rw [← Equiv.prod_comp e.symm, Fintype.prod_option]
      simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk, mul_zero, ins_mk_zero, zero_add, ins_mk_one]
      refine congrArg (kdelta a b * ·) (Finset.prod_congr rfl fun r _ => ?_)
      rw [ins_mk_ge a b J (2 * (r.1 + 1)) (by omega) (by omega),
          ins_mk_ge a b J (2 * (r.1 + 1) + 1) (by omega) (by omega)]
      have h1 : (⟨2 * (r.1 + 1) - 2, by omega⟩ : Fin k) = ⟨2 * r.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨2 * (r.1 + 1) + 1 - 2, by omega⟩ : Fin k) = ⟨2 * r.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2]
    have hprod2 : (∏ s : Fin (k + 2 - 2 * j), x (ins a b J ⟨2 * j + s.1, by omega⟩)) =
        ∏ s : Fin (k + 2 - 2 * j), x (J ⟨2 * j - 2 + s.1, by omega⟩) := by
      apply Finset.prod_congr rfl; intro s _
      rw [ins_mk_ge a b J (2 * j + s.1) (by omega) (by omega)]
      have h1 : (⟨2 * j + s.1 - 2, by omega⟩ : Fin k) = ⟨2 * j - 2 + s.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1]
    rw [hprod1, hprod2]; ring
  have hsum : (∑ a : Fin n, ∑ b : Fin n, basicTensor x (k + 2) j h (ins a b J) * A (ins a b J)) =
      rest * ∑ a : Fin n, A (ins a a J) := by
    simp_rw [hfac]
    have : ∀ a : Fin n, (∑ b : Fin n, kdelta a b * rest * A (ins a b J)) =
        rest * A (ins a a J) := by
      intro a
      simp [kdelta, mul_comm]
    simp_rw [this, ← Finset.mul_sum]
  rw [hsum, hAtr J, mul_zero]

/-! ### Trace identity for `sym0 (basicTensor x (k + 2) j h)` -/

/-- Lift a permutation of `Fin k` to `Fin (k + 2)` fixing `0` and `1`. -/
def liftPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 2)) where
  toFun i :=
    if h0 : i.1 = 0 then 0
    else if h1 : i.1 = 1 then 1
    else ⟨(τ ⟨i.1 - 2, by omega⟩).1 + 2, by omega⟩
  invFun i :=
    if h0 : i.1 = 0 then 0
    else if h1 : i.1 = 1 then 1
    else ⟨(τ.symm ⟨i.1 - 2, by omega⟩).1 + 2, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte, Fin.val_zero]; exact Fin.ext h0.symm
    · by_cases h1 : i.1 = 1
      · simp only [h1, ↓reduceDIte, Fin.val_one, Nat.one_ne_zero]; exact Fin.ext h1.symm
      · simp only [h0, h1, ↓reduceDIte]
        have hn0 : (τ ⟨i.1 - 2, by omega⟩).1 + 2 ≠ 0 := by omega
        have hn1 : (τ ⟨i.1 - 2, by omega⟩).1 + 2 ≠ 1 := by omega
        simp only [hn0, hn1, ↓reduceDIte]
        apply Fin.ext; dsimp
        have : (⟨(τ ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin k) = τ ⟨i.1 - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [this, Equiv.symm_apply_apply]; dsimp; omega
  right_inv i := by
    dsimp only
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte, Fin.val_zero]; exact Fin.ext h0.symm
    · by_cases h1 : i.1 = 1
      · simp only [h1, ↓reduceDIte, Fin.val_one, Nat.one_ne_zero]; exact Fin.ext h1.symm
      · simp only [h0, h1, ↓reduceDIte]
        have hn0 : (τ.symm ⟨i.1 - 2, by omega⟩).1 + 2 ≠ 0 := by omega
        have hn1 : (τ.symm ⟨i.1 - 2, by omega⟩).1 + 2 ≠ 1 := by omega
        simp only [hn0, hn1, ↓reduceDIte]
        apply Fin.ext; dsimp
        have : (⟨(τ.symm ⟨i.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin k) =
            τ.symm ⟨i.1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, Equiv.apply_symm_apply]; dsimp; omega

@[simp] lemma liftPerm_zero {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    liftPerm τ 0 = 0 := by simp [liftPerm]

@[simp] lemma liftPerm_one {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    liftPerm τ 1 = 1 := by simp [liftPerm]

@[simp] lemma liftPerm_add_two {k : ℕ} (τ : Equiv.Perm (Fin k)) (r : Fin k) :
    liftPerm τ ⟨r.1 + 2, by omega⟩ = ⟨(τ r).1 + 2, by omega⟩ := by simp [liftPerm]

lemma ins_comp_liftPerm {n k : ℕ} (a b : Fin n) (J : Fin k → Fin n)
    (τ : Equiv.Perm (Fin k)) :
    ins a b J ∘ liftPerm τ = ins a b (J ∘ τ) := by
  funext i
  change ins a b J (liftPerm τ i) = ins a b (J ∘ τ) i
  by_cases h0 : i.1 = 0
  · have hi : i = 0 := Fin.ext h0
    subst hi; simp
  · by_cases h1 : i.1 = 1
    · have hi : i = 1 := Fin.ext h1
      subst hi; simp
    · let r : Fin k := ⟨i.1 - 2, by omega⟩
      have hi : i = ⟨r.1 + 2, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [hi, liftPerm_add_two, ins_mk_ge a b J ((τ r).1 + 2) (by omega) (by omega),
          ins_mk_ge a b (J ∘ τ) (r.1 + 2) (by omega) (by omega)]
      simp

/-- Fiber sum over permutations `σ` sending `0 ↦ u` and `1 ↦ v`, evaluated on `ins a a J ∘ σ⁻¹`. -/
def traceFiber {n k j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ k + 2)
    (J : Fin k → Fin n) (u v : Fin (k + 2)) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 2)) => σ 0 = u ∧ σ 1 = v),
    ∑ a : Fin n, basicTensor x (k + 2) j h (ins a a J ∘ σ.symm)

lemma trace_sym0_eq_sum_fibers {n k j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ k + 2)
    (J : Fin k → Fin n) :
    ∑ a : Fin n, sym0 (basicTensor x (k + 2) j h) (ins a a J) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 ≠ p.2),
        traceFiber x h J p.1 p.2 := by
  unfold sym0 traceFiber
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (k + 2))))]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Fin (k + 2)))))
    (t := Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 ≠ p.2))
    (g := fun σ : Equiv.Perm (Fin (k + 2)) => (σ 0, σ 1))
    (f := fun σ => ∑ a : Fin n, basicTensor x (k + 2) j h (ins a a J ∘ σ.symm))
    (by
      intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      intro heq
      have := σ.injective heq
      simp at this)
  have hinv : (∑ i : Equiv.Perm (Fin (k + 2)),
      ∑ a : Fin n, basicTensor x (k + 2) j h (ins a a J ∘ ⇑((Equiv.inv (Equiv.Perm (Fin (k + 2)))) i))) =
      ∑ σ : Equiv.Perm (Fin (k + 2)),
        ∑ a : Fin n, basicTensor x (k + 2) j h (ins a a J ∘ σ.symm) := rfl
  rw [hinv, ← hfib]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext σ; simp [Prod.ext_iff]

/-- If `π` maps `0 ↦ u` and `1 ↦ v`, then `traceFiber` reduces to summing over `Perm (Fin k)`. -/
lemma traceFiber_eq_sum_liftPerm {n k j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ k + 2)
    (J : Fin k → Fin n) (u v : Fin (k + 2)) (π : Equiv.Perm (Fin (k + 2)))
    (hu : π 0 = u) (hv : π 1 = v) :
    traceFiber x h J u v =
      ∑ τ : Equiv.Perm (Fin k),
        ∑ a : Fin n, basicTensor x (k + 2) j h (ins a a (J ∘ τ) ∘ π.symm) := by
  unfold traceFiber
  symm
  refine Finset.sum_bij (fun (τ : Equiv.Perm (Fin k)) _ => π * liftPerm τ.symm) ?_ ?_ ?_ ?_
  · intro τ _
    simp [hu, hv]
  · intro τ₁ _ τ₂ _ heq
    have hmul : liftPerm τ₁.symm = liftPerm τ₂.symm := mul_left_cancel heq
    have hinv : τ₁.symm = τ₂.symm := by
      ext r
      have := congr_arg (fun f => (f ⟨r.1 + 2, by omega⟩).1) hmul
      simp only [liftPerm_add_two] at this
      omega
    exact Equiv.symm_bijective.injective hinv
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let ρ : Equiv.Perm (Fin (k + 2)) := π⁻¹ * σ
    have hρ0 : ρ 0 = 0 := by
      change π.symm (σ 0) = 0; rw [hσ.1, ← hu]; simp
    have hρ1 : ρ 1 = 1 := by
      change π.symm (σ 1) = 1; rw [hσ.2, ← hv]; simp
    have hρ_ge : ∀ r : Fin k, 2 ≤ (ρ ⟨r.1 + 2, by omega⟩).1 := by
      intro r
      have hne0 : ρ ⟨r.1 + 2, by omega⟩ ≠ 0 := by
        rw [← hρ0]; intro heq
        have h' := congr_arg Fin.val (ρ.injective heq); simp at h'
      have hne1 : ρ ⟨r.1 + 2, by omega⟩ ≠ 1 := by
        rw [← hρ1]; intro heq
        have h' := congr_arg Fin.val (ρ.injective heq); simp at h'
      have h0' : (ρ ⟨r.1 + 2, by omega⟩).1 ≠ 0 := fun h0 => hne0 (Fin.ext h0)
      have h1' : (ρ ⟨r.1 + 2, by omega⟩).1 ≠ 1 := fun h1 => hne1 (Fin.ext h1)
      omega
    have hρs0 : ρ.symm 0 = 0 := ρ.symm_apply_eq.mpr hρ0.symm
    have hρs1 : ρ.symm 1 = 1 := ρ.symm_apply_eq.mpr hρ1.symm
    have hρs_ge : ∀ r : Fin k, 2 ≤ (ρ.symm ⟨r.1 + 2, by omega⟩).1 := by
      intro r
      have hne0 : ρ.symm ⟨r.1 + 2, by omega⟩ ≠ 0 := by
        rw [← hρs0]; intro heq
        have h' := congr_arg Fin.val (ρ.symm.injective heq); simp at h'
      have hne1 : ρ.symm ⟨r.1 + 2, by omega⟩ ≠ 1 := by
        rw [← hρs1]; intro heq
        have h' := congr_arg Fin.val (ρ.symm.injective heq); simp at h'
      have h0' : (ρ.symm ⟨r.1 + 2, by omega⟩).1 ≠ 0 := fun h0 => hne0 (Fin.ext h0)
      have h1' : (ρ.symm ⟨r.1 + 2, by omega⟩).1 ≠ 1 := fun h1 => hne1 (Fin.ext h1)
      omega
    let τ : Equiv.Perm (Fin k) :=
      { toFun := fun r => ⟨(ρ.symm ⟨r.1 + 2, by omega⟩).1 - 2, by have := hρs_ge r; omega⟩
        invFun := fun r => ⟨(ρ ⟨r.1 + 2, by omega⟩).1 - 2, by have := hρ_ge r; omega⟩
        left_inv := fun r => by
          apply Fin.ext; dsimp
          have hg := hρs_ge r
          have : (⟨(ρ.symm ⟨r.1 + 2, by omega⟩).1 - 2 + 2, by omega⟩ : Fin (k + 2)) =
              ρ.symm ⟨r.1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, Equiv.apply_symm_apply]; dsimp; omega
        right_inv := fun r => by
          apply Fin.ext; dsimp
          have hg := hρ_ge r
          have : (⟨(ρ ⟨r.1 + 2, by omega⟩).1 - 2 + 2, by omega⟩ : Fin (k + 2)) =
              ρ ⟨r.1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, Equiv.symm_apply_apply]; dsimp; omega }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    have hlift : liftPerm τ.symm = ρ := by
      ext i
      by_cases h0 : i.1 = 0
      · have hi : i = 0 := Fin.ext h0
        subst hi; simp [hρ0]
      · by_cases h1 : i.1 = 1
        · have hi : i = 1 := Fin.ext h1
          subst hi; simp [hρ1]
        · have hg := hρ_ge ⟨i.1 - 2, by omega⟩
          have hi : (⟨i.1 - 2 + 2, by omega⟩ : Fin (k + 2)) = i := Fin.ext (by dsimp; omega)
          rw [hi] at hg
          simp only [liftPerm, h0, h1, ↓reduceDIte, τ, Equiv.symm_mk, Equiv.coe_fn_mk]
          rw [hi]; omega
    rw [hlift]
    exact mul_inv_cancel_left π σ
  · intro τ _
    congr 1; ext a
    have hcomp : ins a a J ∘ (π * liftPerm τ.symm).symm =
        ins a a (J ∘ τ) ∘ π.symm := by
      funext i
      change ins a a J (liftPerm τ (π.symm i)) = ins a a (J ∘ τ) (π.symm i)
      exact congr_fun (ins_comp_liftPerm a a J τ) (π.symm i)
    rw [hcomp]

/-- Symmetry invariance of `traceFiber`: if `ρ` preserves `basicTensor`, then
`traceFiber` is unchanged under `(u, v) ↦ (ρ u, ρ v)`. -/
lemma traceFiber_symm {n k j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ k + 2)
    (J : Fin k → Fin n) (u v : Fin (k + 2)) (ρ : Equiv.Perm (Fin (k + 2)))
    (hρ : ∀ I, basicTensor x (k + 2) j h (I ∘ ρ.symm) = basicTensor x (k + 2) j h I) :
    traceFiber x h J (ρ u) (ρ v) = traceFiber x h J u v := by
  unfold traceFiber
  refine Finset.sum_bij (fun σ _ => ρ⁻¹ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨by change ρ.symm (σ 0) = u; rw [hσ.1]; simp,
           by change ρ.symm (σ 1) = v; rw [hσ.2]; simp⟩
  · intro σ₁ _ σ₂ _ heq
    exact mul_left_cancel heq
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨ρ * σ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by change ρ (σ 0) = ρ u; rw [hσ.1],
           by change ρ (σ 1) = ρ v; rw [hσ.2]⟩
  · intro σ _
    congr 1; ext a
    have hcomp : ins a a J ∘ (ρ⁻¹ * σ).symm = (ins a a J ∘ σ.symm) ∘ ρ := by
      funext i; rfl
    rw [hcomp]
    have := hρ ((ins a a J ∘ σ.symm) ∘ ρ)
    simpa [Function.comp_assoc] using this

/-- Concrete evaluation of Case 1: `(u, v) = (0, 1)` when `1 ≤ j`. -/
lemma traceFiber_case1 {n k j : ℕ} (x : Fin n → ℝ) (hj : 1 ≤ j) (h : 2 * j ≤ k + 2)
    (J : Fin k → Fin n) :
    traceFiber x h J 0 1 =
      (n : ℝ) * sym0 (basicTensor x k (j - 1) (by omega)) J := by
  rw [traceFiber_eq_sum_liftPerm x h J 0 1 1 rfl rfl]
  unfold sym0
  rw [Finset.mul_sum]
  congr 1; ext τ
  have hterm : ∀ a : Fin n,
      basicTensor x (k + 2) j h (ins a a (J ∘ τ) ∘ (1 : Equiv.Perm (Fin (k + 2))).symm) =
      basicTensor x k (j - 1) (by omega) (J ∘ τ) := by
    intro a
    change basicTensor x (k + 2) j h (ins a a (J ∘ τ)) = _
    unfold basicTensor
    have hprod1 : (∏ r : Fin j, kdelta (ins a a (J ∘ τ) ⟨2 * r.1, by omega⟩)
        (ins a a (J ∘ τ) ⟨2 * r.1 + 1, by omega⟩)) =
        ∏ r : Fin (j - 1), kdelta ((J ∘ τ) ⟨2 * r.1, by omega⟩)
          ((J ∘ τ) ⟨2 * r.1 + 1, by omega⟩) := by
      let e : Fin j ≃ Option (Fin (j - 1)) :=
        { toFun := fun r => if hr : r.1 = 0 then none else some ⟨r.1 - 1, by omega⟩
          invFun := fun o => match o with
            | none => ⟨0, by omega⟩
            | some r => ⟨r.1 + 1, by omega⟩
          left_inv := fun r => by
            by_cases hr : r.1 = 0
            · simp [hr]; exact Fin.ext hr.symm
            · simp [hr]; exact Fin.ext (by dsimp; omega)
          right_inv := fun o => by
            cases o with
            | none => simp
            | some r => simp }
      rw [← Equiv.prod_comp e.symm, Fintype.prod_option]
      simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk, mul_zero, ins_mk_zero, zero_add, ins_mk_one,
        kdelta_self, one_mul]
      apply Finset.prod_congr rfl; intro r _
      rw [ins_mk_ge a a (J ∘ τ) (2 * (r.1 + 1)) (by omega) (by omega),
          ins_mk_ge a a (J ∘ τ) (2 * (r.1 + 1) + 1) (by omega) (by omega)]
      have h1 : (⟨2 * (r.1 + 1) - 2, by omega⟩ : Fin k) = ⟨2 * r.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨2 * (r.1 + 1) + 1 - 2, by omega⟩ : Fin k) = ⟨2 * r.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2]
    have hprod2 : (∏ s : Fin (k + 2 - 2 * j), x (ins a a (J ∘ τ) ⟨2 * j + s.1, by omega⟩)) =
        ∏ s : Fin (k - 2 * (j - 1)), x ((J ∘ τ) ⟨2 * (j - 1) + s.1, by omega⟩) := by
      let e : Fin (k + 2 - 2 * j) ≃ Fin (k - 2 * (j - 1)) :=
        Fin.castOrderIso (by omega) |>.toEquiv
      rw [← Equiv.prod_comp e]
      congr 1; ext s
      rw [ins_mk_ge a a (J ∘ τ) (2 * j + s.1) (by omega) (by omega)]
      congr 2; exact Fin.ext (by simp [e]; omega)
    rw [hprod1, hprod2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Concrete evaluation of Case 2: `(u, v) = (0, 2)` when `2 ≤ j`. -/
lemma traceFiber_case2 {n k j : ℕ} (x : Fin n → ℝ) (hj : 2 ≤ j) (h : 2 * j ≤ k + 2)
    (J : Fin k → Fin n) :
    traceFiber x h J 0 ⟨2, by omega⟩ =
      sym0 (basicTensor x k (j - 1) (by omega)) J := by
  let π : Equiv.Perm (Fin (k + 2)) := Equiv.swap 1 ⟨2, by omega⟩
  have hu : π 0 = 0 := by
    have h01 : (0 : Fin (k + 2)) ≠ 1 := by intro heq; have := congr_arg Fin.val heq; simp at this
    have h02 : (0 : Fin (k + 2)) ≠ ⟨2, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; simp at this
    exact Equiv.swap_apply_of_ne_of_ne h01 h02
  have hv : π 1 = ⟨2, by omega⟩ := by simp [π]
  rw [traceFiber_eq_sum_liftPerm x h J 0 ⟨2, by omega⟩ π hu hv]
  unfold sym0
  congr 1; ext τ
  let I : Fin n → Fin (k + 2) → Fin n := fun a => ins a a (J ∘ τ) ∘ π.symm
  have hI0 : ∀ a, I a ⟨0, by omega⟩ = a := fun a => by
    change ins a a (J ∘ τ) (π.symm 0) = a
    have : π.symm 0 = 0 := by simpa [π] using hu
    rw [this, ins_zero]
  have hI1 : ∀ a, I a ⟨1, by omega⟩ = (J ∘ τ) ⟨0, by omega⟩ := fun a => by
    change ins a a (J ∘ τ) (π.symm 1) = (J ∘ τ) ⟨0, by omega⟩
    have h1 : π.symm 1 = ⟨2, by omega⟩ := by simp [π]
    rw [h1, ins_mk_ge a a (J ∘ τ) 2 (by omega) (by omega)]
  have hI2 : ∀ a, I a ⟨2, by omega⟩ = a := fun a => by
    change ins a a (J ∘ τ) (π.symm ⟨2, by omega⟩) = a
    have h1 : π.symm ⟨2, by omega⟩ = 1 := by simp [π]
    rw [h1, ins_one]
  have hI3 : ∀ a, I a ⟨3, by omega⟩ = (J ∘ τ) ⟨1, by omega⟩ := fun a => by
    change ins a a (J ∘ τ) (π.symm ⟨3, by omega⟩) = (J ∘ τ) ⟨1, by omega⟩
    have h31 : (⟨3, by omega⟩ : Fin (k + 2)) ≠ 1 := by
      intro heq; have := congr_arg Fin.val heq; simp at this
    have h32 : (⟨3, by omega⟩ : Fin (k + 2)) ≠ ⟨2, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; simp at this
    have h1 : π.symm ⟨3, by omega⟩ = ⟨3, by omega⟩ := by
      simpa [π] using Equiv.swap_apply_of_ne_of_ne h31 h32
    rw [h1, ins_mk_ge a a (J ∘ τ) 3 (by omega) (by omega)]
  have hIge : ∀ a (m : ℕ) (hm : m < k + 2), 4 ≤ m →
      I a ⟨m, hm⟩ = (J ∘ τ) ⟨m - 2, by omega⟩ := fun a m hm h4 => by
    have hne1 : (⟨m, hm⟩ : Fin (k + 2)) ≠ 1 := by
      intro heq; have := congr_arg Fin.val heq; simp at this; omega
    have hne2 : (⟨m, hm⟩ : Fin (k + 2)) ≠ ⟨2, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; simp at this; omega
    have hfix : π.symm ⟨m, hm⟩ = ⟨m, hm⟩ := by
      simpa [π] using Equiv.swap_apply_of_ne_of_ne hne1 hne2
    change ins a a (J ∘ τ) (π.symm ⟨m, hm⟩) = (J ∘ τ) ⟨m - 2, by omega⟩
    rw [hfix, ins_mk_ge a a (J ∘ τ) m hm (by omega)]
  let rest : ℝ :=
    (∏ r : Fin (j - 2),
      kdelta ((J ∘ τ) ⟨2 * r.1 + 2, by omega⟩) ((J ∘ τ) ⟨2 * r.1 + 3, by omega⟩)) *
    (∏ s : Fin (k - 2 * (j - 1)), x ((J ∘ τ) ⟨2 * (j - 1) + s.1, by omega⟩))
  have hfac : ∀ a : Fin n,
      basicTensor x (k + 2) j h (I a) =
        kdelta a ((J ∘ τ) ⟨0, by omega⟩) * kdelta a ((J ∘ τ) ⟨1, by omega⟩) * rest := by
    intro a
    unfold basicTensor rest
    have hprod1 : (∏ r : Fin j, kdelta (I a ⟨2 * r.1, by omega⟩) (I a ⟨2 * r.1 + 1, by omega⟩)) =
        kdelta a ((J ∘ τ) ⟨0, by omega⟩) * kdelta a ((J ∘ τ) ⟨1, by omega⟩) *
        ∏ r : Fin (j - 2), kdelta ((J ∘ τ) ⟨2 * r.1 + 2, by omega⟩)
          ((J ∘ τ) ⟨2 * r.1 + 3, by omega⟩) := by
      let e : Fin j ≃ Fin 2 ⊕ Fin (j - 2) :=
        { toFun := fun r => if hr : r.1 < 2 then Sum.inl ⟨r.1, hr⟩ else Sum.inr ⟨r.1 - 2, by omega⟩
          invFun := fun s => match s with
            | Sum.inl c => ⟨c.1, by omega⟩
            | Sum.inr r => ⟨r.1 + 2, by omega⟩
          left_inv := fun r => by
            by_cases hr : r.1 < 2
            · simp [hr]
            · simp [hr]; exact Fin.ext (by dsimp; omega)
          right_inv := fun s => by
            cases s with
            | inl c => simp [c.2]
            | inr r => simp }
      rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type, Fin.prod_univ_two]
      simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, mul_zero,
        zero_add, mul_one, hI0, hI1, hI2, hI3]
      refine congrArg ((kdelta a ((J ∘ τ) ⟨0, by omega⟩) * kdelta a ((J ∘ τ) ⟨1, by omega⟩)) * ·)
        (Finset.prod_congr rfl fun r _ => ?_)
      rw [hIge a (2 * (r.1 + 2)) (by omega) (by omega),
          hIge a (2 * (r.1 + 2) + 1) (by omega) (by omega)]
      have h1 : (⟨2 * (r.1 + 2) - 2, by omega⟩ : Fin k) = ⟨2 * r.1 + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨2 * (r.1 + 2) + 1 - 2, by omega⟩ : Fin k) = ⟨2 * r.1 + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2]
    have hprod2 : (∏ s : Fin (k + 2 - 2 * j), x (I a ⟨2 * j + s.1, by omega⟩)) =
        ∏ s : Fin (k - 2 * (j - 1)), x ((J ∘ τ) ⟨2 * (j - 1) + s.1, by omega⟩) := by
      let e : Fin (k + 2 - 2 * j) ≃ Fin (k - 2 * (j - 1)) :=
        Fin.castOrderIso (by omega) |>.toEquiv
      rw [← Equiv.prod_comp e]
      congr 1; ext s
      rw [hIge a (2 * j + s.1) (by omega) (by omega)]
      congr 2; exact Fin.ext (by simp [e]; omega)
    rw [hprod1, hprod2]; ring
  rw [Finset.sum_congr rfl (fun a _ => hfac a), ← Finset.sum_mul, sum_kdelta_kdelta]
  unfold basicTensor rest
  rw [← mul_assoc]
  congr 1
  let e : Fin (j - 1) ≃ Option (Fin (j - 2)) :=
    { toFun := fun r => if hr : r.1 = 0 then none else some ⟨r.1 - 1, by omega⟩
      invFun := fun o => match o with
        | none => ⟨0, by omega⟩
        | some r => ⟨r.1 + 1, by omega⟩
      left_inv := fun r => by
        by_cases hr : r.1 = 0
        · simp [hr]; exact Fin.ext hr.symm
        · simp [hr]; exact Fin.ext (by dsimp; omega)
      right_inv := fun o => by
        cases o with
        | none => simp
        | some r => simp }
  rw [← Equiv.prod_comp e.symm, Fintype.prod_option]
  simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk, mul_zero, zero_add]
  refine congrArg (kdelta ((J ∘ τ) ⟨0, by omega⟩) ((J ∘ τ) ⟨1, by omega⟩) * ·)
    (Finset.prod_congr rfl fun r _ => ?_)
  have h1 : (⟨2 * (r.1 + 1), by omega⟩ : Fin k) = ⟨2 * r.1 + 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨2 * (r.1 + 1) + 1, by omega⟩ : Fin k) = ⟨2 * r.1 + 3, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2]

/-- Concrete evaluation of Case 3: `(u, v) = (0, 2*j)` when `1 ≤ j` and `2*j < k + 2`. -/
lemma traceFiber_case3 {n k j : ℕ} (x : Fin n → ℝ) (hj : 1 ≤ j) (h : 2 * j < k + 2)
    (J : Fin k → Fin n) :
    traceFiber x (by omega : 2 * j ≤ k + 2) J 0 ⟨2 * j, h⟩ =
      sym0 (basicTensor x k (j - 1) (by omega)) J := by
  let π : Equiv.Perm (Fin (k + 2)) := Equiv.swap 1 ⟨2 * j, h⟩
  have hu : π 0 = 0 := by
    have h01 : (0 : Fin (k + 2)) ≠ 1 := by intro heq; have := congr_arg Fin.val heq; simp at this
    have h02 : (0 : Fin (k + 2)) ≠ ⟨2 * j, h⟩ := by
      intro heq; have := congr_arg Fin.val heq; simp at this; omega
    exact Equiv.swap_apply_of_ne_of_ne h01 h02
  have hv : π 1 = ⟨2 * j, h⟩ := by simp [π]
  rw [traceFiber_eq_sum_liftPerm x (by omega) J 0 ⟨2 * j, h⟩ π hu hv]
  unfold sym0
  let I : Equiv.Perm (Fin k) → Fin n → Fin (k + 2) → Fin n :=
    fun τ a => ins a a (J ∘ τ) ∘ π.symm
  congr 1; ext τ
  have hI0 : ∀ a, I τ a ⟨0, by omega⟩ = a := fun a => by
    change ins a a (J ∘ τ) (π.symm 0) = a
    have : π.symm 0 = 0 := by simpa [π] using hu
    rw [this, ins_zero]
  have hI1 : ∀ a, I τ a ⟨1, by omega⟩ = (J ∘ τ) ⟨2 * (j - 1), by omega⟩ := fun a => by
    change ins a a (J ∘ τ) (π.symm 1) = (J ∘ τ) ⟨2 * (j - 1), by omega⟩
    have h1 : π.symm 1 = ⟨2 * j, h⟩ := by simp [π]
    rw [h1, ins_mk_ge a a (J ∘ τ) (2 * j) h (by omega)]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hI2j : ∀ a, I τ a ⟨2 * j, h⟩ = a := fun a => by
    change ins a a (J ∘ τ) (π.symm ⟨2 * j, h⟩) = a
    have h1 : π.symm ⟨2 * j, h⟩ = 1 := by simp [π]
    rw [h1, ins_one]
  have hIfix : ∀ a (m : ℕ) (hm : m < k + 2), 2 ≤ m → m ≠ 2 * j →
      I τ a ⟨m, hm⟩ = (J ∘ τ) ⟨m - 2, by omega⟩ := fun a m hm h2 h2j => by
    have hne1 : (⟨m, hm⟩ : Fin (k + 2)) ≠ 1 := by
      intro heq; have := congr_arg Fin.val heq; simp at this; omega
    have hne2 : (⟨m, hm⟩ : Fin (k + 2)) ≠ ⟨2 * j, h⟩ := by
      intro heq; have := congr_arg Fin.val heq; exact h2j this
    have hfix : π.symm ⟨m, hm⟩ = ⟨m, hm⟩ := by
      simpa [π] using Equiv.swap_apply_of_ne_of_ne hne1 hne2
    change ins a a (J ∘ τ) (π.symm ⟨m, hm⟩) = (J ∘ τ) ⟨m - 2, by omega⟩
    rw [hfix, ins_mk_ge a a (J ∘ τ) m hm h2]
  let rest : ℝ :=
    (∏ r : Fin (j - 1), kdelta ((J ∘ τ) ⟨2 * r.1, by omega⟩) ((J ∘ τ) ⟨2 * r.1 + 1, by omega⟩)) *
    (∏ s : Fin (k - 2 * (j - 1) - 1), x ((J ∘ τ) ⟨2 * (j - 1) + 1 + s.1, by omega⟩))
  have hfac : ∀ a : Fin n,
      basicTensor x (k + 2) j (by omega) (I τ a) =
        kdelta a ((J ∘ τ) ⟨2 * (j - 1), by omega⟩) * x a * rest := by
    intro a
    unfold basicTensor rest
    have hprod1 : (∏ r : Fin j, kdelta (I τ a ⟨2 * r.1, by omega⟩)
        (I τ a ⟨2 * r.1 + 1, by omega⟩)) =
        kdelta a ((J ∘ τ) ⟨2 * (j - 1), by omega⟩) *
        ∏ r : Fin (j - 1), kdelta ((J ∘ τ) ⟨2 * r.1, by omega⟩)
          ((J ∘ τ) ⟨2 * r.1 + 1, by omega⟩) := by
      let e : Fin j ≃ Option (Fin (j - 1)) :=
        { toFun := fun r => if hr : r.1 = 0 then none else some ⟨r.1 - 1, by omega⟩
          invFun := fun o => match o with
            | none => ⟨0, by omega⟩
            | some r => ⟨r.1 + 1, by omega⟩
          left_inv := fun r => by
            by_cases hr : r.1 = 0
            · simp [hr]; exact Fin.ext hr.symm
            · simp [hr]; exact Fin.ext (by dsimp; omega)
          right_inv := fun o => by
            cases o with
            | none => simp
            | some r => simp }
      rw [← Equiv.prod_comp e.symm, Fintype.prod_option]
      simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk, mul_zero, zero_add, hI0, hI1]
      congr 1; apply Finset.prod_congr rfl; intro r _
      rw [hIfix a (2 * (r.1 + 1)) (by omega) (by omega) (by omega),
          hIfix a (2 * (r.1 + 1) + 1) (by omega) (by omega) (by omega)]
      have h1 : (⟨2 * (r.1 + 1) - 2, by omega⟩ : Fin k) = ⟨2 * r.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨2 * (r.1 + 1) + 1 - 2, by omega⟩ : Fin k) = ⟨2 * r.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2]
    have hprod2 : (∏ s : Fin (k + 2 - 2 * j), x (I τ a ⟨2 * j + s.1, by omega⟩)) =
        x a * ∏ s : Fin (k - 2 * (j - 1) - 1), x ((J ∘ τ) ⟨2 * (j - 1) + 1 + s.1, by omega⟩) := by
      let e : Fin (k + 2 - 2 * j) ≃ Option (Fin (k - 2 * (j - 1) - 1)) :=
        { toFun := fun s => if hs : s.1 = 0 then none else some ⟨s.1 - 1, by omega⟩
          invFun := fun o => match o with
            | none => ⟨0, by omega⟩
            | some s => ⟨s.1 + 1, by omega⟩
          left_inv := fun s => by
            by_cases hs : s.1 = 0
            · simp [hs]; exact Fin.ext hs.symm
            · simp [hs]; exact Fin.ext (by dsimp; omega)
          right_inv := fun o => by
            cases o with
            | none => simp
            | some s => simp }
      rw [← Equiv.prod_comp e.symm, Fintype.prod_option]
      simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk, add_zero, hI2j]
      congr 1; congr 1; ext s
      rw [hIfix a (2 * j + (s.1 + 1)) (by omega) (by omega) (by omega)]
      congr 2; exact Fin.ext (by dsimp; omega)
    rw [hprod1, hprod2]; ring
  rw [Finset.sum_congr rfl (fun a _ => hfac a), ← Finset.sum_mul, sum_kdelta_mul]
  unfold basicTensor rest
  have hprod2 : x ((J ∘ τ) ⟨2 * (j - 1), by omega⟩) *
      (∏ s : Fin (k - 2 * (j - 1) - 1), x ((J ∘ τ) ⟨2 * (j - 1) + 1 + s.1, by omega⟩)) =
      ∏ s : Fin (k - 2 * (j - 1)), x ((J ∘ τ) ⟨2 * (j - 1) + s.1, by omega⟩) := by
    let e : Fin (k - 2 * (j - 1)) ≃ Option (Fin (k - 2 * (j - 1) - 1)) :=
      { toFun := fun s => if hs : s.1 = 0 then none else some ⟨s.1 - 1, by omega⟩
        invFun := fun o => match o with
          | none => ⟨0, by omega⟩
          | some s => ⟨s.1 + 1, by omega⟩
        left_inv := fun s => by
          by_cases hs : s.1 = 0
          · simp [hs]; exact Fin.ext hs.symm
          · simp [hs]; exact Fin.ext (by dsimp; omega)
        right_inv := fun o => by
          cases o with
          | none => simp
          | some s => simp }
    rw [← Equiv.prod_comp e.symm, Fintype.prod_option]
    simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk, add_zero]
    congr 1; congr 1; ext s
    congr 2; exact Fin.ext (by dsimp; omega)
  rw [← hprod2]; ring

/-- Concrete evaluation of Case 4: `(u, v) = (k, k + 1)` when `2 * j ≤ k`. -/
lemma traceFiber_case4 {n k j : ℕ} (x : Fin n → ℝ) (hx : ∑ a : Fin n, x a ^ 2 = 1)
    (hk : 2 * j ≤ k) (J : Fin k → Fin n) :
    traceFiber x (by omega : 2 * j ≤ k + 2) J ⟨k, by omega⟩ ⟨k + 1, by omega⟩ =
      sym0 (basicTensor x k j hk) J := by
  let π : Equiv.Perm (Fin (k + 2)) :=
    { toFun := fun i =>
        if h0 : i.1 = 0 then ⟨k, by omega⟩
        else if h1 : i.1 = 1 then ⟨k + 1, by omega⟩
        else ⟨i.1 - 2, by omega⟩
      invFun := fun i =>
        if hk0 : i.1 = k then 0
        else if hk1 : i.1 = k + 1 then 1
        else ⟨i.1 + 2, by omega⟩
      left_inv := fun i => by
        dsimp only
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
        · by_cases h1 : i.1 = 1
          · have hne : k + 1 ≠ k := by omega
            simp only [h1, Nat.one_ne_zero, ↓reduceDIte, hne]; exact Fin.ext h1.symm
          · simp only [h0, h1, ↓reduceDIte]
            have hne0 : i.1 - 2 ≠ k := by omega
            have hne1 : i.1 - 2 ≠ k + 1 := by omega
            simp only [hne0, hne1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      right_inv := fun i => by
        dsimp only
        by_cases hk0 : i.1 = k
        · simp only [hk0, ↓reduceDIte, Fin.val_zero]; exact Fin.ext hk0.symm
        · by_cases hk1 : i.1 = k + 1
          · have hne : k + 1 ≠ k := by omega
            simp only [hk1, hne, ↓reduceDIte, Fin.val_one, Nat.one_ne_zero]; exact Fin.ext hk1.symm
          · simp only [hk0, hk1, ↓reduceDIte]
            have hn0 : i.1 + 2 ≠ 0 := by omega
            have hn1 : i.1 + 2 ≠ 1 := by omega
            simp only [hn0, hn1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega) }
  have hu : π 0 = ⟨k, by omega⟩ := by simp [π]
  have hv : π 1 = ⟨k + 1, by omega⟩ := by simp [π]
  rw [traceFiber_eq_sum_liftPerm x (by omega) J _ _ π hu hv]
  unfold sym0
  congr 1; ext τ
  have hIlt : ∀ a (m : ℕ) (hm : m < k),
      (ins a a (J ∘ τ) ∘ π.symm) ⟨m, by omega⟩ = (J ∘ τ) ⟨m, hm⟩ := fun a m hm => by
    change ins a a (J ∘ τ) (π.symm ⟨m, by omega⟩) = (J ∘ τ) ⟨m, hm⟩
    have h1 : π.symm ⟨m, by omega⟩ = ⟨m + 2, by omega⟩ := by
      simp [π, Nat.ne_of_lt hm, show m ≠ k + 1 by omega]
    rw [h1, ins_mk_ge a a (J ∘ τ) (m + 2) (by omega) (by omega)]
    rfl
  have hIk : ∀ a, (ins a a (J ∘ τ) ∘ π.symm) ⟨k, by omega⟩ = a := fun a => by
    change ins a a (J ∘ τ) (π.symm ⟨k, by omega⟩) = a
    have h1 : π.symm ⟨k, by omega⟩ = 0 := by simp [π]
    rw [h1, ins_zero]
  have hIk1 : ∀ a, (ins a a (J ∘ τ) ∘ π.symm) ⟨k + 1, by omega⟩ = a := fun a => by
    change ins a a (J ∘ τ) (π.symm ⟨k + 1, by omega⟩) = a
    have h1 : π.symm ⟨k + 1, by omega⟩ = 1 := by simp [π]
    rw [h1, ins_one]
  have hfac : ∀ a : Fin n,
      basicTensor x (k + 2) j (by omega) (ins a a (J ∘ τ) ∘ π.symm) =
        x a ^ 2 * basicTensor x k j hk (J ∘ τ) := by
    intro a
    unfold basicTensor
    have hprod1 : (∏ r : Fin j, kdelta ((ins a a (J ∘ τ) ∘ π.symm) ⟨2 * r.1, by omega⟩)
        ((ins a a (J ∘ τ) ∘ π.symm) ⟨2 * r.1 + 1, by omega⟩)) =
        ∏ r : Fin j, kdelta ((J ∘ τ) ⟨2 * r.1, by omega⟩) ((J ∘ τ) ⟨2 * r.1 + 1, by omega⟩) := by
      congr 1; ext r
      rw [hIlt a (2 * r.1) (by omega), hIlt a (2 * r.1 + 1) (by omega)]
    have hprod2 : (∏ s : Fin (k + 2 - 2 * j),
        x ((ins a a (J ∘ τ) ∘ π.symm) ⟨2 * j + s.1, by omega⟩)) =
        x a ^ 2 * ∏ s : Fin (k - 2 * j), x ((J ∘ τ) ⟨2 * j + s.1, by omega⟩) := by
      let e : Fin (k + 2 - 2 * j) ≃ Fin 2 ⊕ Fin (k - 2 * j) :=
        { toFun := fun s =>
            if hs : s.1 < k - 2 * j then Sum.inr ⟨s.1, hs⟩
            else Sum.inl ⟨s.1 - (k - 2 * j), by omega⟩
          invFun := fun o => match o with
            | Sum.inl c => ⟨k - 2 * j + c.1, by omega⟩
            | Sum.inr s => ⟨s.1, by omega⟩
          left_inv := fun s => by
            by_cases hs : s.1 < k - 2 * j
            · simp [hs]
            · simp [hs]; exact Fin.ext (by dsimp; omega)
          right_inv := fun o => by
            cases o with
            | inl c =>
              have hge : ¬ (k - 2 * j + c.1 < k - 2 * j) := by omega
              simp [hge]
            | inr s => simp [s.2] }
      rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type, Fin.prod_univ_two]
      congr 1
      · simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero]
        have h0 : (⟨2 * j + (k - 2 * j), by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h1 : (⟨2 * j + (k - 2 * j + 1), by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h0, h1, hIk, hIk1, sq]
      · congr 1; ext s
        simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk]
        rw [hIlt a (2 * j + s.1) (by omega)]
    rw [hprod1, hprod2]; ring
  rw [Finset.sum_congr rfl (fun a _ => hfac a), ← Finset.sum_mul, hx, one_mul]

/-! ### Symmetries of `basicTensor` -/

/-- Swapping the two elements of pair `r < j` preserves `basicTensor`. -/
lemma basicTensor_swap_pair_inner {n m j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ m)
    (r : Fin j) (I : Fin m → Fin n) :
    basicTensor x m j h (I ∘ Equiv.swap ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩) =
      basicTensor x m j h I := by
  unfold basicTensor
  congr 1
  · congr 1; ext r'
    by_cases hrr : r' = r
    · subst hrr
      simp [kdelta_comm]
    · have hne1 : (⟨2 * r'.1, by omega⟩ : Fin m) ≠ ⟨2 * r.1, by omega⟩ := by
        intro heq; apply hrr; exact Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega)
      have hne2 : (⟨2 * r'.1, by omega⟩ : Fin m) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
        intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
      have hne3 : (⟨2 * r'.1 + 1, by omega⟩ : Fin m) ≠ ⟨2 * r.1, by omega⟩ := by
        intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
      have hne4 : (⟨2 * r'.1 + 1, by omega⟩ : Fin m) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
        intro heq; apply hrr; exact Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega)
      simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
  · congr 1; ext s
    have hne1 : (⟨2 * j + s.1, by omega⟩ : Fin m) ≠ ⟨2 * r.1, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    have hne2 : (⟨2 * j + s.1, by omega⟩ : Fin m) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Permuting the `j` pairs among themselves preserves `basicTensor`. -/
def permPairs {m j : ℕ} (h : 2 * j ≤ m) (π : Equiv.Perm (Fin j)) : Equiv.Perm (Fin m) where
  toFun i :=
    if hi : i.1 < 2 * j then ⟨2 * (π ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by omega⟩
    else i
  invFun i :=
    if hi : i.1 < 2 * j then ⟨2 * (π.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by omega⟩
    else i
  left_inv i := by
    by_cases hi : i.1 < 2 * j
    · have hi' : 2 * (π ⟨i.1 / 2, by omega⟩).1 + i.1 % 2 < 2 * j := by omega
      have hd : (2 * (π ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 = (π ⟨i.1 / 2, by omega⟩).1 := by
        omega
      have hm : (2 * (π ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) % 2 = i.1 % 2 := by omega
      simp only [hi, hi', ↓reduceDIte]
      apply Fin.ext; dsimp
      have heq : (⟨(2 * (π ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2, by omega⟩ : Fin j) =
          π ⟨i.1 / 2, by omega⟩ := Fin.ext hd
      rw [heq, Equiv.symm_apply_apply, hm]; dsimp; omega
    · simp [hi]
  right_inv i := by
    by_cases hi : i.1 < 2 * j
    · have hi' : 2 * (π.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2 < 2 * j := by omega
      have hd : (2 * (π.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 =
          (π.symm ⟨i.1 / 2, by omega⟩).1 := by omega
      have hm : (2 * (π.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) % 2 = i.1 % 2 := by omega
      simp only [hi, hi', ↓reduceDIte]
      apply Fin.ext; dsimp
      have heq : (⟨(2 * (π.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2, by omega⟩ : Fin j) =
          π.symm ⟨i.1 / 2, by omega⟩ := Fin.ext hd
      rw [heq, Equiv.apply_symm_apply, hm]; dsimp; omega
    · simp [hi]

lemma permPairs_even {m j : ℕ} (h : 2 * j ≤ m) (π : Equiv.Perm (Fin j)) (r : Fin j) :
    permPairs h π ⟨2 * r.1, by omega⟩ = ⟨2 * (π r).1, by omega⟩ := by
  have hlt : 2 * r.1 < 2 * j := by omega
  simp only [permPairs, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
  apply Fin.ext; dsimp
  have : (⟨2 * r.1 / 2, by omega⟩ : Fin j) = r := Fin.ext (by dsimp; omega)
  rw [this]; omega

lemma permPairs_odd {m j : ℕ} (h : 2 * j ≤ m) (π : Equiv.Perm (Fin j)) (r : Fin j) :
    permPairs h π ⟨2 * r.1 + 1, by omega⟩ = ⟨2 * (π r).1 + 1, by omega⟩ := by
  have hlt : 2 * r.1 + 1 < 2 * j := by omega
  simp only [permPairs, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
  apply Fin.ext; dsimp
  have : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin j) = r := Fin.ext (by dsimp; omega)
  rw [this]; omega

lemma basicTensor_permPairs {n m j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ m)
    (π : Equiv.Perm (Fin j)) (I : Fin m → Fin n) :
    basicTensor x m j h (I ∘ permPairs h π) = basicTensor x m j h I := by
  unfold basicTensor
  congr 1
  · rw [← Equiv.prod_comp π (fun r => kdelta (I ⟨2 * r.1, by omega⟩) (I ⟨2 * r.1 + 1, by omega⟩))]
    congr 1; ext r
    change kdelta (I (permPairs h π ⟨2 * r.1, by omega⟩))
        (I (permPairs h π ⟨2 * r.1 + 1, by omega⟩)) = _
    rw [permPairs_even, permPairs_odd]
  · congr 1; ext s
    have hge : ¬ (2 * j + s.1 < 2 * j) := by omega
    simp [permPairs, hge]

/-- Swapping two singleton indices `a, b ≥ 2 * j` preserves `basicTensor`. -/
lemma basicTensor_swap_sing {n m j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ m)
    (a b : Fin m) (ha : 2 * j ≤ a.1) (hb : 2 * j ≤ b.1) (I : Fin m → Fin n) :
    basicTensor x m j h (I ∘ Equiv.swap a b) = basicTensor x m j h I := by
  unfold basicTensor
  congr 1
  · congr 1; ext r
    have hne1 : (⟨2 * r.1, by omega⟩ : Fin m) ≠ a := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    have hne2 : (⟨2 * r.1, by omega⟩ : Fin m) ≠ b := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    have hne3 : (⟨2 * r.1 + 1, by omega⟩ : Fin m) ≠ a := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    have hne4 : (⟨2 * r.1 + 1, by omega⟩ : Fin m) ≠ b := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
  · let sa : Fin (m - 2 * j) := ⟨a.1 - 2 * j, by omega⟩
    let sb : Fin (m - 2 * j) := ⟨b.1 - 2 * j, by omega⟩
    rw [← Equiv.prod_comp (Equiv.swap sa sb) (fun s => x (I ⟨2 * j + s.1, by omega⟩))]
    congr 1; ext s
    change x (I (Equiv.swap a b ⟨2 * j + s.1, by omega⟩)) =
      x (I ⟨2 * j + (Equiv.swap sa sb s).1, by omega⟩)
    have h1 : (⟨2 * j + sa.1, by omega⟩ : Fin m) = a := Fin.ext (by dsimp [sa]; omega)
    have h2 : (⟨2 * j + sb.1, by omega⟩ : Fin m) = b := Fin.ext (by dsimp [sb]; omega)
    by_cases hsa : s = sa
    · subst hsa; simp [h1, h2]
    · by_cases hsb : s = sb
      · subst hsb; simp [h1, h2]
      · have hne1 : (⟨2 * j + s.1, by omega⟩ : Fin m) ≠ a := by
          intro heq; apply hsa; exact Fin.ext (by have := congr_arg Fin.val heq; dsimp [sa] at this ⊢; omega)
        have hne2 : (⟨2 * j + s.1, by omega⟩ : Fin m) ≠ b := by
          intro heq; apply hsb; exact Fin.ext (by have := congr_arg Fin.val heq; dsimp [sb] at this ⊢; omega)
        simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hsa hsb]

/-- Symmetry of `traceFiber` in `u` and `v`. -/
lemma traceFiber_comm {n k j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ k + 2)
    (J : Fin k → Fin n) (u v : Fin (k + 2)) :
    traceFiber x h J v u = traceFiber x h J u v := by
  unfold traceFiber
  let sw : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 1
  refine Finset.sum_bij (fun σ _ => σ * sw) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨by change σ (sw 0) = u; simp [sw, hσ.2],
           by change σ (sw 1) = v; simp [sw, hσ.1]⟩
  · intro σ₁ _ σ₂ _ heq
    exact mul_right_cancel heq
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨σ * sw, ?_, by simp [sw]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by change σ (sw 0) = v; simp [sw, hσ.2],
           by change σ (sw 1) = u; simp [sw, hσ.1]⟩
  · intro σ _
    congr 1; ext a
    have hcomp : ins a a J ∘ (σ * sw).symm = ins a a J ∘ σ.symm := by
      funext i
      change ins a a J (sw.symm (σ.symm i)) = ins a a J (σ.symm i)
      by_cases h0 : (σ.symm i).1 = 0
      · have hi : σ.symm i = 0 := Fin.ext h0
        rw [hi]; simp [sw]
      · by_cases h1 : (σ.symm i).1 = 1
        · have hi : σ.symm i = 1 := Fin.ext h1
          rw [hi]; simp [sw]
        · have hne0 : σ.symm i ≠ 0 := fun heq => h0 (congr_arg Fin.val heq)
          have hne1 : σ.symm i ≠ 1 := fun heq => h1 (congr_arg Fin.val heq)
          simp [sw, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    rw [hcomp]

/-- Helper for Case 1: `u, v < 2*j` in the same pair. -/
lemma traceFiber_eq_case1 {n k j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ k + 2)
    (J : Fin k → Fin n) (u v : Fin (k + 2))
    (hu : u.1 < 2 * j) (hv : v.1 < 2 * j) (huv : u ≠ v) (hsame : u.1 / 2 = v.1 / 2) :
    traceFiber x h J u v = (n : ℝ) * sym0 (basicTensor x k (j - 1) (by omega)) J := by
  have hj : 1 ≤ j := by omega
  let r : Fin j := ⟨u.1 / 2, by omega⟩
  let sw0 : Equiv.Perm (Fin j) := Equiv.swap ⟨0, by omega⟩ r
  let ρ1 : Equiv.Perm (Fin (k + 2)) := permPairs h sw0
  have hρ1 : ∀ I, basicTensor x (k + 2) j h (I ∘ ρ1.symm) = basicTensor x (k + 2) j h I :=
    fun I => basicTensor_permPairs x h sw0.symm I
  have hsw0 : sw0 ⟨0, by omega⟩ = r := Equiv.swap_apply_left _ _
  have h0 : ρ1 0 = ⟨2 * r.1, by omega⟩ := by
    change permPairs h sw0 ⟨2 * (⟨0, by omega⟩ : Fin j).1, by omega⟩ = ⟨2 * r.1, by omega⟩
    rw [permPairs_even]; exact Fin.ext (by simp [hsw0])
  have h1 : ρ1 1 = ⟨2 * r.1 + 1, by omega⟩ := by
    change permPairs h sw0 ⟨2 * (⟨0, by omega⟩ : Fin j).1 + 1, by omega⟩ = ⟨2 * r.1 + 1, by omega⟩
    rw [permPairs_odd]; exact Fin.ext (by simp [hsw0])
  have hmod : (u.1 = 2 * r.1 ∧ v.1 = 2 * r.1 + 1) ∨ (u.1 = 2 * r.1 + 1 ∧ v.1 = 2 * r.1) := by
    have hne : u.1 ≠ v.1 := fun heq => huv (Fin.ext heq)
    dsimp [r]; omega
  have hsym := traceFiber_symm x h J 0 1 ρ1 hρ1
  rw [traceFiber_case1 x hj h J] at hsym
  rcases hmod with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
  · have hu_eq : ρ1 0 = u := by rw [h0]; exact Fin.ext hu'.symm
    have hv_eq : ρ1 1 = v := by rw [h1]; exact Fin.ext hv'.symm
    rwa [hu_eq, hv_eq] at hsym
  · rw [traceFiber_comm]
    have hv_eq : ρ1 0 = v := by rw [h0]; exact Fin.ext hv'.symm
    have hu_eq : ρ1 1 = u := by rw [h1]; exact Fin.ext hu'.symm
    rwa [hv_eq, hu_eq] at hsym

/-- Helper for Case 2: `u, v < 2*j` in different pairs. -/
lemma traceFiber_eq_case2 {n k j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ k + 2)
    (J : Fin k → Fin n) (u v : Fin (k + 2))
    (hu : u.1 < 2 * j) (hv : v.1 < 2 * j) (hdiff : u.1 / 2 ≠ v.1 / 2) :
    traceFiber x h J u v = sym0 (basicTensor x k (j - 1) (by omega)) J := by
  have hj : 2 ≤ j := by omega
  let r1 : Fin j := ⟨u.1 / 2, by omega⟩
  let r2 : Fin j := ⟨v.1 / 2, by omega⟩
  have hr12 : r1 ≠ r2 := fun heq => hdiff (congr_arg Fin.val heq)
  have hstep1 : traceFiber x h J u v = traceFiber x h J ⟨2 * r1.1, by omega⟩ v := by
    by_cases he : u.1 % 2 = 0
    · congr 1; exact Fin.ext (by dsimp [r1]; omega)
    · let sw1 : Equiv.Perm (Fin (k + 2)) :=
        Equiv.swap ⟨2 * r1.1, by omega⟩ ⟨2 * r1.1 + 1, by omega⟩
      have hsw1 : ∀ I, basicTensor x (k + 2) j h (I ∘ sw1.symm) = basicTensor x (k + 2) j h I :=
        fun I => basicTensor_swap_pair_inner x h r1 I
      have hu_eq : sw1 ⟨2 * r1.1, by omega⟩ = u := by
        simp only [sw1, Equiv.swap_apply_left]; exact Fin.ext (by dsimp [r1]; omega)
      have hv_eq : sw1 v = v := by
        have hne1 : v ≠ ⟨2 * r1.1, by omega⟩ := by
          intro heq; apply hdiff; have := congr_arg Fin.val heq; dsimp [r1] at this; omega
        have hne2 : v ≠ ⟨2 * r1.1 + 1, by omega⟩ := by
          intro heq; apply hdiff; have := congr_arg Fin.val heq; dsimp [r1] at this; omega
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      have hsym := traceFiber_symm x h J ⟨2 * r1.1, by omega⟩ v sw1 hsw1
      rwa [hu_eq, hv_eq] at hsym
  have hstep2 : traceFiber x h J ⟨2 * r1.1, by omega⟩ v =
      traceFiber x h J ⟨2 * r1.1, by omega⟩ ⟨2 * r2.1, by omega⟩ := by
    by_cases he : v.1 % 2 = 0
    · congr 1; exact Fin.ext (by dsimp [r2]; omega)
    · let sw2 : Equiv.Perm (Fin (k + 2)) :=
        Equiv.swap ⟨2 * r2.1, by omega⟩ ⟨2 * r2.1 + 1, by omega⟩
      have hsw2 : ∀ I, basicTensor x (k + 2) j h (I ∘ sw2.symm) = basicTensor x (k + 2) j h I :=
        fun I => basicTensor_swap_pair_inner x h r2 I
      have hv_eq : sw2 ⟨2 * r2.1, by omega⟩ = v := by
        simp only [sw2, Equiv.swap_apply_left]; exact Fin.ext (by dsimp [r2]; omega)
      have hu_eq : sw2 ⟨2 * r1.1, by omega⟩ = ⟨2 * r1.1, by omega⟩ := by
        have hne1 : (⟨2 * r1.1, by omega⟩ : Fin (k + 2)) ≠ ⟨2 * r2.1, by omega⟩ := by
          intro heq; apply hr12; exact Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega)
        have hne2 : (⟨2 * r1.1, by omega⟩ : Fin (k + 2)) ≠ ⟨2 * r2.1 + 1, by omega⟩ := by
          intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      have hsym := traceFiber_symm x h J ⟨2 * r1.1, by omega⟩ ⟨2 * r2.1, by omega⟩ sw2 hsw2
      rwa [hu_eq, hv_eq] at hsym
  rw [hstep1, hstep2]
  let σ1 : Equiv.Perm (Fin j) := Equiv.swap ⟨0, by omega⟩ r1
  let r2' : Fin j := σ1.symm r2
  have hr2'_ne0 : r2' ≠ ⟨0, by omega⟩ := by
    intro heq
    have : r2 = σ1 ⟨0, by omega⟩ := (Equiv.symm_apply_eq σ1).mp heq
    rw [Equiv.swap_apply_left] at this
    exact hr12 this.symm
  let πj : Equiv.Perm (Fin j) := σ1 * Equiv.swap ⟨1, by omega⟩ r2'
  have hπ0 : πj ⟨0, by omega⟩ = r1 := by
    have h01 : (⟨0, by omega⟩ : Fin j) ≠ ⟨1, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; simp at this
    simp [πj, Equiv.swap_apply_of_ne_of_ne h01 hr2'_ne0.symm, σ1]
  have hπ1 : πj ⟨1, by omega⟩ = r2 := by simp [πj, r2']
  let ρ : Equiv.Perm (Fin (k + 2)) := permPairs h πj
  have hρ : ∀ I, basicTensor x (k + 2) j h (I ∘ ρ.symm) = basicTensor x (k + 2) j h I :=
    fun I => basicTensor_permPairs x h πj.symm I
  have hu_eq : ρ 0 = ⟨2 * r1.1, by omega⟩ := by
    change permPairs h πj ⟨2 * (⟨0, by omega⟩ : Fin j).1, by omega⟩ = ⟨2 * r1.1, by omega⟩
    rw [permPairs_even]; exact Fin.ext (by simp [hπ0])
  have hv_eq : ρ ⟨2, by omega⟩ = ⟨2 * r2.1, by omega⟩ := by
    change permPairs h πj ⟨2 * (⟨1, by omega⟩ : Fin j).1, by omega⟩ = ⟨2 * r2.1, by omega⟩
    rw [permPairs_even]; exact Fin.ext (by simp [hπ1])
  have hsym := traceFiber_symm x h J 0 ⟨2, by omega⟩ ρ hρ
  rw [hu_eq, hv_eq, traceFiber_case2 x hj h J] at hsym
  exact hsym

/-- Helper for Case 3: `u < 2*j` and `2*j ≤ v`. -/
lemma traceFiber_eq_case3 {n k j : ℕ} (x : Fin n → ℝ) (h : 2 * j ≤ k + 2)
    (J : Fin k → Fin n) (u v : Fin (k + 2))
    (hu : u.1 < 2 * j) (hv : 2 * j ≤ v.1) :
    traceFiber x h J u v = sym0 (basicTensor x k (j - 1) (by omega)) J := by
  have hj : 1 ≤ j := by omega
  have hlt : 2 * j < k + 2 := by omega
  let r : Fin j := ⟨u.1 / 2, by omega⟩
  have hstep1 : traceFiber x h J u v = traceFiber x h J ⟨2 * r.1, by omega⟩ v := by
    by_cases he : u.1 % 2 = 0
    · congr 1; exact Fin.ext (by dsimp [r]; omega)
    · let sw : Equiv.Perm (Fin (k + 2)) :=
        Equiv.swap ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩
      have hsw : ∀ I, basicTensor x (k + 2) j h (I ∘ sw.symm) = basicTensor x (k + 2) j h I :=
        fun I => basicTensor_swap_pair_inner x h r I
      have hu_eq : sw ⟨2 * r.1, by omega⟩ = u := by
        simp only [sw, Equiv.swap_apply_left]; exact Fin.ext (by dsimp [r]; omega)
      have hv_eq : sw v = v := by
        have hne1 : v ≠ ⟨2 * r.1, by omega⟩ := by
          intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
        have hne2 : v ≠ ⟨2 * r.1 + 1, by omega⟩ := by
          intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      have hsym := traceFiber_symm x h J ⟨2 * r.1, by omega⟩ v sw hsw
      rwa [hu_eq, hv_eq] at hsym
  rw [hstep1]
  let sw0 : Equiv.Perm (Fin j) := Equiv.swap ⟨0, by omega⟩ r
  let ρ1 : Equiv.Perm (Fin (k + 2)) := permPairs h sw0
  have hρ1 : ∀ I, basicTensor x (k + 2) j h (I ∘ ρ1.symm) = basicTensor x (k + 2) j h I :=
    fun I => basicTensor_permPairs x h sw0.symm I
  have hsw0 : sw0 ⟨0, by omega⟩ = r := Equiv.swap_apply_left _ _
  have hu_eq : ρ1 0 = ⟨2 * r.1, by omega⟩ := by
    change permPairs h sw0 ⟨2 * (⟨0, by omega⟩ : Fin j).1, by omega⟩ = ⟨2 * r.1, by omega⟩
    rw [permPairs_even]; exact Fin.ext (by simp [hsw0])
  have hv_eq : ρ1 v = v := by
    have hge : ¬ (v.1 < 2 * j) := by omega
    simp [ρ1, permPairs, hge]
  have hsym1 := traceFiber_symm x h J 0 v ρ1 hρ1
  rw [hu_eq, hv_eq] at hsym1
  rw [hsym1]
  let sw2 : Equiv.Perm (Fin (k + 2)) := Equiv.swap ⟨2 * j, hlt⟩ v
  have hsw2 : ∀ I, basicTensor x (k + 2) j h (I ∘ sw2.symm) = basicTensor x (k + 2) j h I :=
    fun I => basicTensor_swap_sing x h ⟨2 * j, hlt⟩ v (by simp) hv I
  have h0_eq : sw2 0 = 0 := by
    have hne1 : (0 : Fin (k + 2)) ≠ ⟨2 * j, hlt⟩ := by
      intro heq; have := congr_arg Fin.val heq; simp at this; omega
    have hne2 : (0 : Fin (k + 2)) ≠ v := by
      intro heq; have := congr_arg Fin.val heq; simp at this; omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hv_eq2 : sw2 ⟨2 * j, hlt⟩ = v := by simp [sw2]
  have hsym2 := traceFiber_symm x h J 0 ⟨2 * j, hlt⟩ sw2 hsw2
  rw [h0_eq, hv_eq2, traceFiber_case3 x hj hlt J] at hsym2
  exact hsym2

/-- Helper for Case 4: `2*j ≤ u` and `2*j ≤ v`, `u ≠ v`. -/
lemma traceFiber_eq_case4 {n k j : ℕ} (x : Fin n → ℝ) (hx : ∑ a : Fin n, x a ^ 2 = 1)
    (h : 2 * j ≤ k + 2) (J : Fin k → Fin n) (u v : Fin (k + 2))
    (hu : 2 * j ≤ u.1) (hv : 2 * j ≤ v.1) (huv : u ≠ v) :
    traceFiber x h J u v = sym0 (basicTensor x k j (by omega)) J := by
  have hk : 2 * j ≤ k := by
    have hne : u.1 ≠ v.1 := fun heq => huv (Fin.ext heq)
    omega
  let sw1 : Equiv.Perm (Fin (k + 2)) := Equiv.swap ⟨k, by omega⟩ u
  have hsw1 : ∀ I, basicTensor x (k + 2) j h (I ∘ sw1.symm) = basicTensor x (k + 2) j h I :=
    fun I => basicTensor_swap_sing x h ⟨k, by omega⟩ u (by simp; omega) hu I
  let v' : Fin (k + 2) := sw1.symm v
  have hv' : 2 * j ≤ v'.1 := by
    dsimp [v', sw1]
    by_cases h1 : v = ⟨k, by omega⟩
    · rw [h1, Equiv.swap_apply_left]; exact hu
    · by_cases h2 : v = u
      · exact absurd h2.symm huv
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hv
  have hv'_nek : v' ≠ ⟨k, by omega⟩ := by
    intro heq
    have : v = sw1 ⟨k, by omega⟩ := (Equiv.symm_apply_eq sw1).mp heq
    rw [Equiv.swap_apply_left] at this
    exact huv this.symm
  have hu_eq : sw1 ⟨k, by omega⟩ = u := by simp [sw1]
  have hv_eq : sw1 v' = v := by simp [v']
  have hsym1 := traceFiber_symm x h J ⟨k, by omega⟩ v' sw1 hsw1
  rw [hu_eq, hv_eq] at hsym1
  rw [hsym1]
  let sw2 : Equiv.Perm (Fin (k + 2)) := Equiv.swap ⟨k + 1, by omega⟩ v'
  have hsw2 : ∀ I, basicTensor x (k + 2) j h (I ∘ sw2.symm) = basicTensor x (k + 2) j h I :=
    fun I => basicTensor_swap_sing x h ⟨k + 1, by omega⟩ v' (by simp; omega) hv' I
  have hk_eq : sw2 ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
    have hne1 : (⟨k, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hv'_nek.symm
  have hv'_eq : sw2 ⟨k + 1, by omega⟩ = v' := by simp [sw2]
  have hsym2 := traceFiber_symm x h J ⟨k, by omega⟩ ⟨k + 1, by omega⟩ sw2 hsw2
  rw [hk_eq, hv'_eq, traceFiber_case4 x hx hk J] at hsym2
  exact hsym2

private lemma card_filter_add_card_filter_not' {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p)]
  congr 1; ext x; simp; tauto

/-- The master trace identity for `sym0 (basicTensor x (k + 2) j h)`. -/
lemma trace_sym0_basicTensor {n k j : ℕ} (x : Fin n → ℝ) (hx : ∑ a : Fin n, x a ^ 2 = 1)
    (h : 2 * j ≤ k + 2) (J : Fin k → Fin n) :
    ∑ a : Fin n, sym0 (basicTensor x (k + 2) j h) (ins a a J) =
      (if hj : 1 ≤ j then
        ((2 * j * (2 * (k + 2) + n - 2 * j - 2) : ℕ) : ℝ) *
          sym0 (basicTensor x k (j - 1) (by omega)) J
      else 0) +
      (if hk : 2 * j ≤ k then
        (((k + 2 - 2 * j) * (k + 1 - 2 * j) : ℕ) : ℝ) *
          sym0 (basicTensor x k j hk) J
      else 0) := by
  rw [trace_sym0_eq_sum_fibers x h J]
  let U := Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 ≠ p.2)
  let S1 := U.filter (fun p => p.1.1 < 2 * j ∧ p.2.1 < 2 * j ∧ p.1.1 / 2 = p.2.1 / 2)
  let S2 := U.filter (fun p => p.1.1 < 2 * j ∧ p.2.1 < 2 * j ∧ p.1.1 / 2 ≠ p.2.1 / 2)
  let S3a := U.filter (fun p => p.1.1 < 2 * j ∧ 2 * j ≤ p.2.1)
  let S3b := U.filter (fun p => 2 * j ≤ p.1.1 ∧ p.2.1 < 2 * j)
  let S4 := U.filter (fun p => 2 * j ≤ p.1.1 ∧ 2 * j ≤ p.2.1)
  have hpart : ∀ f : Fin (k + 2) × Fin (k + 2) → ℝ,
      ∑ p ∈ U, f p =
        (∑ p ∈ S1, f p) + (∑ p ∈ S2, f p) + (∑ p ∈ S3a, f p) +
        (∑ p ∈ S3b, f p) + (∑ p ∈ S4, f p) := by
    intro f
    have hsplit1 : ∑ p ∈ U, f p =
        (∑ p ∈ U.filter (fun p => p.1.1 < 2 * j), f p) +
        (∑ p ∈ U.filter (fun p => ¬ (p.1.1 < 2 * j)), f p) :=
      (Finset.sum_filter_add_sum_filter_not U _ f).symm
    have hsplit2 : ∑ p ∈ U.filter (fun p => p.1.1 < 2 * j), f p =
        (∑ p ∈ U.filter (fun p => p.1.1 < 2 * j ∧ p.2.1 < 2 * j), f p) +
        (∑ p ∈ S3a, f p) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p.2.1 < 2 * j)]
      congr 1
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext p; simp [Finset.mem_filter, and_assoc]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext p; simp [S3a, Finset.mem_filter, not_lt, and_assoc]
    have hsplit3 : ∑ p ∈ U.filter (fun p => p.1.1 < 2 * j ∧ p.2.1 < 2 * j), f p =
        (∑ p ∈ S1, f p) + (∑ p ∈ S2, f p) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p.1.1 / 2 = p.2.1 / 2)]
      congr 1 <;> (apply Finset.sum_congr _ (fun _ _ => rfl); ext p; simp [S1, S2, and_assoc])
    have hsplit4 : ∑ p ∈ U.filter (fun p => ¬ (p.1.1 < 2 * j)), f p =
        (∑ p ∈ S3b, f p) + (∑ p ∈ S4, f p) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p.2.1 < 2 * j)]
      congr 1
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext p; simp [S3b, Finset.mem_filter, not_lt, and_assoc]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext p; simp [S4, Finset.mem_filter, not_lt, and_assoc]
    linarith
  rw [hpart]
  let A : Finset (Fin (k + 2)) := Finset.univ.filter (fun i => i.1 < 2 * j)
  let B : Finset (Fin (k + 2)) := Finset.univ.filter (fun i => 2 * j ≤ i.1)
  have hAcard : A.card = 2 * j := by
    let emb : Fin (2 * j) → Fin (k + 2) := fun r => ⟨r.1, by omega⟩
    have hAeq : A = Finset.image emb Finset.univ := by
      ext i; simp only [A, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · rintro ⟨r, rfl⟩; exact r.2
    have hinj : Function.Injective emb := fun a b hab => Fin.ext (by simpa [emb] using congr_arg Fin.val hab)
    rw [hAeq, Finset.card_image_of_injective Finset.univ hinj,
      Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = k + 2 - 2 * j := by
    have hAB : A.card + B.card = k + 2 := by
      have := card_filter_add_card_filter_not' (Finset.univ : Finset (Fin (k + 2)))
        (fun i => i.1 < 2 * j)
      have hB' : B = Finset.univ.filter (fun i : Fin (k + 2) => ¬ i.1 < 2 * j) := by
        ext i; simp [B]
      rw [hB', this, Finset.card_univ, Fintype.card_fin]
    omega
  have hS1card : S1.card = 2 * j := by
    let f1 : Fin (2 * j) → Fin (k + 2) × Fin (k + 2) := fun r =>
      (⟨r.1, by omega⟩, ⟨if r.1 % 2 = 0 then r.1 + 1 else r.1 - 1, by
        split_ifs <;> omega⟩)
    have hS1eq : S1 = Finset.image f1 Finset.univ := by
      ext ⟨u, v⟩
      simp only [S1, U, f1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨huv, hu, hv, hdiv⟩
        refine ⟨⟨u.1, hu⟩, ?_⟩
        apply Prod.ext
        · exact Fin.ext rfl
        · apply Fin.ext; dsimp
          have hne : u.1 ≠ v.1 := fun heq => huv (Fin.ext heq)
          split_ifs <;> omega
      · rintro ⟨r, heq⟩
        have hu : u = ⟨r.1, by omega⟩ := congr_arg Prod.fst heq |>.symm
        have hv : v = ⟨if r.1 % 2 = 0 then r.1 + 1 else r.1 - 1, by split_ifs <;> omega⟩ :=
          congr_arg Prod.snd heq |>.symm
        subst hu hv
        refine ⟨?_, r.2, ?_, ?_⟩
        · intro heq'; have := congr_arg Fin.val heq'; dsimp at this; split_ifs at this <;> omega
        · dsimp; split_ifs <;> omega
        · dsimp; split_ifs <;> omega
    rw [hS1eq, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (congr_arg (fun p => p.1.1) hab)),
      Finset.card_univ, Fintype.card_fin]
  have hS12card : (S1 ∪ S2).card = 2 * j * (2 * j - 1) := by
    have hU12 : S1 ∪ S2 = (A ×ˢ A).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨u, v⟩
      simp only [S1, S2, U, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]
      tauto
    rw [hU12]
    have hdiag : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
      have : (A ×ˢ A).filter (fun p => p.1 = p.2) = A.image (fun a => (a, a)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl⟩
        · rintro ⟨a, ha, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨ha, ha⟩, rfl⟩
      rw [this, Finset.card_image_of_injective _ (fun a b hab => congr_arg Prod.fst hab)]
    have htot := card_filter_add_card_filter_not' (A ×ˢ A) (fun p => p.1 = p.2)
    rw [hdiag, Finset.card_product, hAcard] at htot
    have hneq : (A ×ˢ A).filter (fun p => p.1 ≠ p.2) = (A ×ˢ A).filter (fun p => ¬ p.1 = p.2) := rfl
    rw [hneq]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp at htot ⊢; omega
    · have : 2 * j * (2 * j - 1) + 2 * j = 2 * j * (2 * j) := by
        calc 2 * j * (2 * j - 1) + 2 * j = 2 * j * ((2 * j - 1) + 1) := by ring
          _ = 2 * j * (2 * j) := by congr 1; omega
      omega
  have hS1S2disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, Finset.mem_filter] at hp1 hp2
    exact hp2.2.2.2 hp1.2.2.2
  have hS2card : S2.card = 2 * j * (2 * j - 1) - 2 * j := by
    have := Finset.card_union_of_disjoint hS1S2disj
    rw [hS12card, hS1card] at this
    omega
  have hS3acard : S3a.card = 2 * j * (k + 2 - 2 * j) := by
    have : S3a = A ×ˢ B := by
      ext ⟨u, v⟩
      simp only [S3a, U, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨_, hu, hv⟩; exact ⟨hu, hv⟩
      · rintro ⟨hu, hv⟩
        refine ⟨?_, hu, hv⟩
        intro heq; have := congr_arg Fin.val heq; omega
    rw [this, Finset.card_product, hAcard, hBcard]
  have hS3bcard : S3b.card = (k + 2 - 2 * j) * (2 * j) := by
    have : S3b = B ×ˢ A := by
      ext ⟨u, v⟩
      simp only [S3b, U, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨_, hu, hv⟩; exact ⟨hu, hv⟩
      · rintro ⟨hu, hv⟩
        refine ⟨?_, hu, hv⟩
        intro heq; have := congr_arg Fin.val heq; omega
    rw [this, Finset.card_product, hAcard, hBcard]
  have hS4card : S4.card = (k + 2 - 2 * j) * (k + 1 - 2 * j) := by
    have hU4 : S4 = (B ×ˢ B).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨u, v⟩
      simp only [S4, U, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      tauto
    rw [hU4]
    have hdiag : ((B ×ˢ B).filter (fun p => p.1 = p.2)).card = B.card := by
      have : (B ×ˢ B).filter (fun p => p.1 = p.2) = B.image (fun a => (a, a)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl⟩
        · rintro ⟨a, ha, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨ha, ha⟩, rfl⟩
      rw [this, Finset.card_image_of_injective _ (fun a b hab => congr_arg Prod.fst hab)]
    have htot := card_filter_add_card_filter_not' (B ×ˢ B) (fun p => p.1 = p.2)
    rw [hdiag, Finset.card_product, hBcard] at htot
    have hneq : (B ×ˢ B).filter (fun p => p.1 ≠ p.2) = (B ×ˢ B).filter (fun p => ¬ p.1 = p.2) := rfl
    rw [hneq]
    rcases Nat.eq_zero_or_pos (k + 2 - 2 * j) with h0 | hpos
    · have h1 : k + 1 - 2 * j = 0 := by omega
      rw [h0] at htot ⊢; rw [h1]; omega
    · have : (k + 2 - 2 * j) * (k + 1 - 2 * j) + (k + 2 - 2 * j) =
          (k + 2 - 2 * j) * (k + 2 - 2 * j) := by
        calc (k + 2 - 2 * j) * (k + 1 - 2 * j) + (k + 2 - 2 * j)
            = (k + 2 - 2 * j) * ((k + 1 - 2 * j) + 1) := by ring
          _ = (k + 2 - 2 * j) * (k + 2 - 2 * j) := by congr 1; omega
      omega
  have hsum1 : ∑ p ∈ S1, traceFiber x h J p.1 p.2 =
      if hj : 1 ≤ j then (S1.card : ℝ) * ((n : ℝ) * sym0 (basicTensor x k (j - 1) (by omega)) J)
      else 0 := by
    by_cases hj : 1 ≤ j
    · simp only [hj, ↓reduceDIte]
      have hcongr : ∀ p ∈ S1, traceFiber x h J p.1 p.2 =
          (n : ℝ) * sym0 (basicTensor x k (j - 1) (by omega)) J := by
        intro p hp
        simp only [S1, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact traceFiber_eq_case1 x h J p.1 p.2 hp.2.1 hp.2.2.1 hp.1 hp.2.2.2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    · simp only [hj, ↓reduceDIte]
      have h0 : S1 = ∅ := Finset.card_eq_zero.mp (by rw [hS1card]; omega)
      simp [h0]
  have hsum2 : ∑ p ∈ S2, traceFiber x h J p.1 p.2 =
      if hj : 1 ≤ j then (S2.card : ℝ) * sym0 (basicTensor x k (j - 1) (by omega)) J else 0 := by
    by_cases hj : 1 ≤ j
    · simp only [hj, ↓reduceDIte]
      have hcongr : ∀ p ∈ S2, traceFiber x h J p.1 p.2 =
          sym0 (basicTensor x k (j - 1) (by omega)) J := by
        intro p hp
        simp only [S2, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact traceFiber_eq_case2 x h J p.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    · simp only [hj, ↓reduceDIte]
      have hj0 : j = 0 := by omega
      have h0 : S2 = ∅ := Finset.card_eq_zero.mp (by rw [hS2card, hj0])
      simp [h0]
  have hsum3a : ∑ p ∈ S3a, traceFiber x h J p.1 p.2 =
      if hj : 1 ≤ j then (S3a.card : ℝ) * sym0 (basicTensor x k (j - 1) (by omega)) J else 0 := by
    by_cases hj : 1 ≤ j
    · simp only [hj, ↓reduceDIte]
      have hcongr : ∀ p ∈ S3a, traceFiber x h J p.1 p.2 =
          sym0 (basicTensor x k (j - 1) (by omega)) J := by
        intro p hp
        simp only [S3a, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact traceFiber_eq_case3 x h J p.1 p.2 hp.2.1 hp.2.2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    · simp only [hj, ↓reduceDIte]
      have hj0 : j = 0 := by omega
      have h0 : S3a = ∅ := Finset.card_eq_zero.mp (by rw [hS3acard, hj0]; simp)
      simp [h0]
  have hsum3b : ∑ p ∈ S3b, traceFiber x h J p.1 p.2 =
      if hj : 1 ≤ j then (S3b.card : ℝ) * sym0 (basicTensor x k (j - 1) (by omega)) J else 0 := by
    by_cases hj : 1 ≤ j
    · simp only [hj, ↓reduceDIte]
      have hcongr : ∀ p ∈ S3b, traceFiber x h J p.1 p.2 =
          sym0 (basicTensor x k (j - 1) (by omega)) J := by
        intro p hp
        simp only [S3b, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [traceFiber_comm]
        exact traceFiber_eq_case3 x h J p.2 p.1 hp.2.2 hp.2.1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    · simp only [hj, ↓reduceDIte]
      have hj0 : j = 0 := by omega
      have h0 : S3b = ∅ := Finset.card_eq_zero.mp (by rw [hS3bcard, hj0]; simp)
      simp [h0]
  have hsum4 : ∑ p ∈ S4, traceFiber x h J p.1 p.2 =
      if hk : 2 * j ≤ k then (S4.card : ℝ) * sym0 (basicTensor x k j hk) J else 0 := by
    by_cases hk : 2 * j ≤ k
    · simp only [hk, ↓reduceDIte]
      have hcongr : ∀ p ∈ S4, traceFiber x h J p.1 p.2 =
          sym0 (basicTensor x k j hk) J := by
        intro p hp
        simp only [S4, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact traceFiber_eq_case4 x hx h J p.1 p.2 hp.2.1 hp.2.2 hp.1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    · simp only [hk, ↓reduceDIte]
      have h0 : S4 = ∅ := Finset.card_eq_zero.mp (by
        rw [hS4card]
        have : k + 1 - 2 * j = 0 := by omega
        simp [this])
      simp [h0]
  rw [hsum1, hsum2, hsum3a, hsum3b, hsum4]
  congr 1
  · by_cases hj : 1 ≤ j
    · simp only [hj, ↓reduceDIte]
      rw [hS1card, hS2card, hS3acard, hS3bcard]
      have hcoef : ((2 * j : ℕ) : ℝ) * (n : ℝ) + ((2 * j * (2 * j - 1) - 2 * j : ℕ) : ℝ) +
          ((2 * j * (k + 2 - 2 * j) : ℕ) : ℝ) + (((k + 2 - 2 * j) * (2 * j) : ℕ) : ℝ) =
          ((2 * j * (2 * (k + 2) + n - 2 * j - 2) : ℕ) : ℝ) := by
        have hle1 : 2 * j ≤ 2 * j * (2 * j - 1) := Nat.le_mul_of_pos_right _ (by omega)
        have hnat : 2 * j * n + (2 * j * (2 * j - 1) - 2 * j) +
            2 * j * (k + 2 - 2 * j) + (k + 2 - 2 * j) * (2 * j) =
            2 * j * (2 * (k + 2) + n - 2 * j - 2) := by
          zify [show 1 ≤ 2 * j by omega, hle1, show 2 * j ≤ k + 2 by omega,
                show 2 ≤ 2 * (k + 2) + n - 2 * j by omega,
                show 2 * j ≤ 2 * (k + 2) + n by omega]
          ring
        exact_mod_cast hnat
      linear_combination sym0 (basicTensor x k (j - 1) (by omega)) J * hcoef
    · simp [hj]
  · by_cases hk : 2 * j ≤ k
    · simp [hk, hS4card]
    · simp [hk]

/-! ### Monic Gegenbauer polynomials and harmonic tensors -/

/-- Coefficients `c_{k, j}` of the monic Gegenbauer polynomial `G_k^{(n)}(t) = ∑_j c_{k,j} t^{k - 2j}`. -/
noncomputable def gegenbauerCoeff (n k : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
    -gegenbauerCoeff n k j * (((k - 2 * j) * (k - 2 * j - 1) : ℕ) : ℝ) /
      ((2 * (j + 1) * (2 * k + n - 2 * (j + 1) - 2) : ℕ) : ℝ)

/-- Monic Gegenbauer polynomial `G_k^{(n)}(t)`. -/
noncomputable def gegenbauerPoly (n k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1), gegenbauerCoeff n k j * t ^ (k - 2 * j)

@[simp] lemma gegenbauerPoly_zero (n : ℕ) (t : ℝ) : gegenbauerPoly n 0 t = 1 := by
  simp [gegenbauerPoly, gegenbauerCoeff]

/-- Harmonic (symmetric traceless) `k`-tensor associated to `x ∈ S^{n-1}`. -/
noncomputable def gegenbauerTensor {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (I : Fin k → Fin n) : ℝ :=
  ∑ j : Fin (k / 2 + 1),
    gegenbauerCoeff n k j.1 * sym0 (basicTensor x k j.1 (by omega)) I

lemma gegenbauerTensor_sym {n k : ℕ} (x : Fin n → ℝ) (I : Fin k → Fin n)
    (σ : Equiv.Perm (Fin k)) :
    gegenbauerTensor x k (I ∘ σ) = gegenbauerTensor x k I := by
  unfold gegenbauerTensor
  congr 1; ext j
  rw [sym0_comp]

lemma gegenbauerTensor_traceless {n k : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∑ a : Fin n, x a ^ 2 = 1) (J : Fin k → Fin n) :
    ∑ a : Fin n, gegenbauerTensor x (k + 2) (ins a a J) = 0 := by
  unfold gegenbauerTensor
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  let M := k / 2
  let T : ℕ → ℝ := fun j =>
    if hj : 2 * j ≤ k then sym0 (basicTensor x k j hj) J else 0
  have hterm : ∀ j : Fin ((k + 2) / 2 + 1),
      gegenbauerCoeff n (k + 2) j.1 *
        (∑ a : Fin n, sym0 (basicTensor x (k + 2) j.1 (by omega)) (ins a a J)) =
      (if 1 ≤ j.1 then
        gegenbauerCoeff n (k + 2) j.1 *
          ((2 * j.1 * (2 * (k + 2) + n - 2 * j.1 - 2) : ℕ) : ℝ) * T (j.1 - 1)
      else 0) +
      (if 2 * j.1 ≤ k then
        gegenbauerCoeff n (k + 2) j.1 *
          (((k + 2 - 2 * j.1) * (k + 1 - 2 * j.1) : ℕ) : ℝ) * T j.1
      else 0) := by
    intro j
    rw [trace_sym0_basicTensor x hx (by omega) J, mul_add]
    congr 1
    · by_cases hj : 1 ≤ j.1
      · have hle : 2 * (j.1 - 1) ≤ k := by omega
        simp [hj, T, hle, mul_assoc]
      · simp [hj]
    · by_cases hk : 2 * j.1 ≤ k
      · simp [hk, T, mul_assoc]
      · simp [hk]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin ((k + 2) / 2 + 1),
      if 1 ≤ j.1 then
        gegenbauerCoeff n (k + 2) j.1 *
          ((2 * j.1 * (2 * (k + 2) + n - 2 * j.1 - 2) : ℕ) : ℝ) * T (j.1 - 1)
      else 0) =
      ∑ j : Fin (M + 1),
        gegenbauerCoeff n (k + 2) (j.1 + 1) *
          ((2 * (j.1 + 1) * (2 * (k + 2) + n - 2 * (j.1 + 1) - 2) : ℕ) : ℝ) * T j.1 := by
    let e : Fin ((k + 2) / 2 + 1) ≃ Option (Fin (M + 1)) :=
      { toFun := fun j => if hj : j.1 = 0 then none else some ⟨j.1 - 1, by omega⟩
        invFun := fun o => match o with
          | none => ⟨0, by omega⟩
          | some j => ⟨j.1 + 1, by omega⟩
        left_inv := fun j => by
          by_cases hj : j.1 = 0
          · simp [hj]; exact Fin.ext hj.symm
          · simp [hj]; exact Fin.ext (by dsimp; omega)
        right_inv := fun o => by
          cases o with
          | none => simp
          | some j => simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_option]
    simp [e]
  have h2 : (∑ j : Fin ((k + 2) / 2 + 1),
      if 2 * j.1 ≤ k then
        gegenbauerCoeff n (k + 2) j.1 *
          (((k + 2 - 2 * j.1) * (k + 1 - 2 * j.1) : ℕ) : ℝ) * T j.1
      else 0) =
      ∑ j : Fin (M + 1),
        gegenbauerCoeff n (k + 2) j.1 *
          (((k + 2 - 2 * j.1) * (k + 1 - 2 * j.1) : ℕ) : ℝ) * T j.1 := by
    let e : Fin ((k + 2) / 2 + 1) ≃ Option (Fin (M + 1)) :=
      { toFun := fun j => if hj : j.1 < M + 1 then some ⟨j.1, hj⟩ else none
        invFun := fun o => match o with
          | none => ⟨M + 1, by omega⟩
          | some j => ⟨j.1, by omega⟩
        left_inv := fun j => by
          by_cases hj : j.1 < M + 1
          · simp [hj]
          · simp [hj]; exact Fin.ext (by dsimp; omega)
        right_inv := fun o => by
          cases o with
          | none => simp
          | some j => simp [j.2] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_option]
    have hnot : ¬ (2 * (M + 1) ≤ k) := by omega
    simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk, hnot, ↓reduceIte, zero_add]
    congr 1; ext j
    have hle : 2 * j.1 ≤ k := by omega
    simp [hle]
  rw [h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  have hden_pos : (0 : ℝ) < ((2 * (j.1 + 1) * (2 * (k + 2) + n - 2 * (j.1 + 1) - 2) : ℕ) : ℝ) := by
    have : 0 < 2 * (j.1 + 1) * (2 * (k + 2) + n - 2 * (j.1 + 1) - 2) := by
      have h1 : 0 < 2 * (j.1 + 1) := by omega
      have h2 : 0 < 2 * (k + 2) + n - 2 * (j.1 + 1) - 2 := by omega
      exact Nat.mul_pos h1 h2
    exact_mod_cast this
  have hden_ne : ((2 * (j.1 + 1) * (2 * (k + 2) + n - 2 * (j.1 + 1) - 2) : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt hden_pos
  have hrec : gegenbauerCoeff n (k + 2) (j.1 + 1) *
      ((2 * (j.1 + 1) * (2 * (k + 2) + n - 2 * (j.1 + 1) - 2) : ℕ) : ℝ) =
      -gegenbauerCoeff n (k + 2) j.1 *
        (((k + 2 - 2 * j.1) * (k + 1 - 2 * j.1) : ℕ) : ℝ) := by
    rw [gegenbauerCoeff]
    have hk1 : k + 2 - 2 * j.1 - 1 = k + 1 - 2 * j.1 := by omega
    rw [hk1]
    field_simp [hden_ne]
  rw [hrec]
  ring

/-- Reproducing kernel identity: for unit vectors `x, y ∈ ℝⁿ`,
`tensorInner (gegenbauerTensor x k) (gegenbauerTensor y k) = (k!)^2 * gegenbauerPoly n k (∑ a, x a * y a)`. -/
lemma tensorInner_gegenbauerTensor {n k : ℕ} (hn : 2 ≤ n)
    (x y : Fin n → ℝ) (hx : ∑ a : Fin n, x a ^ 2 = 1) (hy : ∑ a : Fin n, y a ^ 2 = 1) :
    tensorInner (gegenbauerTensor x k) (gegenbauerTensor y k) =
      (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ) * gegenbauerPoly n k (∑ a : Fin n, x a * y a) := by
  have hkill : tensorInner (gegenbauerTensor x k) (gegenbauerTensor y k) =
      tensorInner (gegenbauerTensor x k) (sym0 (basicTensor y k 0 (by omega))) := by
    unfold gegenbauerTensor
    rw [tensorInner_sum_right]
    have h0 : ∀ j : Fin (k / 2 + 1), j.1 ≠ 0 →
        tensorInner (gegenbauerTensor x k)
          (fun I => gegenbauerCoeff n k j.1 * sym0 (basicTensor y k j.1 (by omega)) I) = 0 := by
      intro j hj
      rw [tensorInner_smul_right]
      have hk2 : 2 ≤ k := by omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have hjle : 2 * j.1 ≤ k' + 2 := by have := j.2; omega
      have htr := tensorInner_traceless_sym0_basicTensor (gegenbauerTensor x (k' + 2))
        (gegenbauerTensor_sym x) (gegenbauerTensor_traceless hn x hx) y (by omega) hjle
      rw [htr, mul_zero]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [gegenbauerCoeff]
    · intro j _ hjne
      exact h0 j (fun h => hjne (Fin.ext h))
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hkill]
  have hbasic0 : basicTensor y k 0 (by omega) = rankOne y := by
    ext I
    unfold basicTensor rankOne
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, mul_zero, zero_add]
    rfl
  have hsym0 : sym0 (basicTensor y k 0 (by omega)) =
      fun I => (Nat.factorial k : ℝ) * rankOne y I := by
    ext I
    rw [hbasic0]
    unfold sym0
    simp_rw [rankOne_comp, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsym0, tensorInner_smul_right]
  unfold gegenbauerTensor
  rw [tensorInner_sum_left]
  have hterm : ∀ j : Fin (k / 2 + 1),
      tensorInner (fun I => gegenbauerCoeff n k j.1 * sym0 (basicTensor x k j.1 (by omega)) I)
        (rankOne y) =
      (Nat.factorial k : ℝ) * (gegenbauerCoeff n k j.1 * (∑ a : Fin n, x a * y a) ^ (k - 2 * j.1)) := by
    intro j
    rw [tensorInner_smul_left, tensorInner_sym0_left _ _ (rankOne_comp y),
      tensorInner_basicTensor_rankOne x y (by omega), hy, one_pow, one_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  unfold gegenbauerPoly
  rw [← Fin.sum_univ_eq_sum_range (fun j => gegenbauerCoeff n k j * (∑ a : Fin n, x a * y a) ^ (k - 2 * j))]
  ring

/-- Positive definiteness of `gegenbauerPoly n k` on the unit sphere `S^{n-1}`. -/
theorem gegenbauerPoly_pos_def {n k m : ℕ} (hn : 2 ≤ n)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, gegenbauerPoly n k ⟪x i, x j⟫ := by
  have hnorm : ∀ i : Fin m, ∑ a : Fin n, (x i a) ^ 2 = 1 := by
    intro i
    have h1 : ‖x i‖ ^ 2 = 1 := by rw [hx i]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hinner : ∀ i j : Fin m, ⟪x i, x j⟫ = ∑ a : Fin n, x i a * x j a := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  let S : (Fin k → Fin n) → ℝ := fun I => ∑ i : Fin m, gegenbauerTensor (x i) k I
  have hnn : 0 ≤ tensorInner S S := tensorInner_self_nonneg S
  have hexp : tensorInner S S =
      ((Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) *
        ∑ i : Fin m, ∑ j : Fin m, gegenbauerPoly n k ⟪x i, x j⟫ := by
    dsimp only [S]
    rw [tensorInner_sum_left]
    simp_rw [tensorInner_sum_right]
    have : ∀ i j : Fin m,
        tensorInner (gegenbauerTensor (x i) k) (gegenbauerTensor (x j) k) =
        ((Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) * gegenbauerPoly n k ⟪x i, x j⟫ := by
      intro i j
      rw [tensorInner_gegenbauerTensor hn (x i) (x j) (hnorm i) (hnorm j), hinner i j]
    simp_rw [this, ← Finset.mul_sum]
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ) := by
    have : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact mul_pos this this
  rw [hexp] at hnn
  exact nonneg_of_mul_nonneg_right hnn hfac_pos


/-- Upper enclosures from the odd partial sums of the sine series on `[0, 1]`. -/
theorem sine_upper {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (k : ℕ) :
    Real.sin t ≤ ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ i * (t ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)) := by
  let f (i : ℕ) := t ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)
  have dec : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    apply div_le_div₀ (by positivity)
    · exact pow_le_pow_of_le_one ht ht' (by omega)
    · positivity
    · exact_mod_cast Nat.factorial_le (show 2 * i + 1 ≤ 2 * (i + 1) + 1 by omega)
  apply dec.tendsto_le_alternating_series _ k
  simpa [f, mul_div_assoc] using (Real.hasSum_sin t).tendsto_sum_nat

/-- If `a ∈ [0, 90]` and `(90 - a) * π / 180 ≤ u ≤ 1` with `sin_upper u ≤ t₀`, then `cos (a * π / 180) ≤ t₀`. -/
theorem cos_deg_le_of_sin_upper {a u t₀ : ℝ} (ha90 : a ≤ 90)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hpi : (90 - a) * Real.pi / 180 ≤ u)
    (hsin : ∑ i ∈ Finset.range 7, (-1 : ℝ) ^ i * (u ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)) ≤ t₀) :
    Real.cos (a * Real.pi / 180) ≤ t₀ := by
  have h1 : Real.sin u ≤ t₀ := le_trans (sine_upper hu0 hu1 3) hsin
  have h2 : Real.sin ((90 - a) * Real.pi / 180) ≤ Real.sin u := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have : 0 ≤ 90 - a := by linarith
      have : 0 ≤ Real.pi := le_of_lt Real.pi_pos
      linarith [mul_nonneg (by linarith : 0 ≤ 90 - a) (le_of_lt Real.pi_pos)]
    · linarith [Real.pi_gt_d20]
    · exact hpi
  have h3 : Real.cos (a * Real.pi / 180) = Real.sin ((90 - a) * Real.pi / 180) := by
    rw [show (90 - a) * Real.pi / 180 = Real.pi / 2 - a * Real.pi / 180 by ring, Real.sin_pi_div_two_sub]
  linarith

/-- Delsarte's linear programming upper bound for the Tammes problem `T(N) ≤ a` (in degrees). -/
theorem delsarte_lp_tammes {D N : ℕ} (_hN : 2 ≤ N) {t₀ a : ℝ}
    (ha0 : 0 ≤ a)
    (c : Fin (D + 1) → ℝ)
    (_hc0 : 0 < c 0)
    (hck : ∀ k : Fin (D + 1), 0 ≤ c k)
    (hf_neg : ∀ t : ℝ, -1 ≤ t → t ≤ t₀ →
      ∑ k : Fin (D + 1), c k * gegenbauerPoly 3 k.1 t ≤ 0)
    (hbound : ∑ k : Fin (D + 1), c k * gegenbauerPoly 3 k.1 1 < (N : ℝ) * c 0)
    (hcos : Real.cos (a * Real.pi / 180) ≤ t₀) :
    LeapsInBounds.Tammes.UpperBound N a := by
  intro b x ⟨hunit, hdist⟩
  by_contra! hba

  let f : ℝ → ℝ := fun t => ∑ k : Fin (D + 1), c k * gegenbauerPoly 3 k.1 t
  have hlower : c 0 * (N : ℝ) ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, f ⟪x i, x j⟫ := by
    have hswap : ∑ i : Fin N, ∑ j : Fin N, f ⟪x i, x j⟫ =
        ∑ k : Fin (D + 1), c k * ∑ i : Fin N, ∑ j : Fin N, gegenbauerPoly 3 k.1 ⟪x i, x j⟫ := by
      simp_rw [f]
      calc ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (D + 1), c k * gegenbauerPoly 3 k.1 ⟪x i, x j⟫
          = ∑ i : Fin N, ∑ k : Fin (D + 1), ∑ j : Fin N, c k * gegenbauerPoly 3 k.1 ⟪x i, x j⟫ := by
              congr 1; ext i; exact Finset.sum_comm
        _ = ∑ k : Fin (D + 1), ∑ i : Fin N, ∑ j : Fin N, c k * gegenbauerPoly 3 k.1 ⟪x i, x j⟫ :=
              Finset.sum_comm
        _ = ∑ k : Fin (D + 1), c k * ∑ i : Fin N, ∑ j : Fin N, gegenbauerPoly 3 k.1 ⟪x i, x j⟫ := by
              congr 1; ext k; simp_rw [← Finset.mul_sum]
    rw [hswap]
    have hterm0 : c 0 * ∑ i : Fin N, ∑ j : Fin N, gegenbauerPoly 3 (0 : Fin (D + 1)).1 ⟪x i, x j⟫ =
        c 0 * (N : ℝ) ^ 2 := by
      simp [gegenbauerPoly_zero, sq]
    rw [← hterm0]
    exact Finset.single_le_sum (fun k _ => mul_nonneg (hck k) (gegenbauerPoly_pos_def (by omega) x hunit))
      (Finset.mem_univ (0 : Fin (D + 1)))
  have hupper : ∑ i : Fin N, ∑ j : Fin N, f ⟪x i, x j⟫ ≤ (N : ℝ) * f 1 := by
    have hdiag : ∀ i : Fin N, ⟪x i, x i⟫ = 1 := fun i => by
      rw [real_inner_self_eq_norm_sq, hunit i]; norm_num
    have hoff : ∀ i j : Fin N, i ≠ j → f ⟪x i, x j⟫ ≤ 0 := by
      intro i j hij
      apply hf_neg
      · have hcs := abs_real_inner_le_norm (x i) (x j)
        rw [hunit i, hunit j, mul_one] at hcs
        linarith [(abs_le.mp hcs).1]
      · have hang1 : a * Real.pi / 180 ≤ InnerProductGeometry.angle (x i) (x j) := by
          have : a * Real.pi / 180 ≤ b * Real.pi / 180 := by
            have := Real.pi_pos; nlinarith
          exact le_trans this (hdist i j hij)
        have hang2 : InnerProductGeometry.angle (x i) (x j) ≤ Real.pi :=
          InnerProductGeometry.angle_le_pi _ _
        have hcos_le : Real.cos (InnerProductGeometry.angle (x i) (x j)) ≤ Real.cos (a * Real.pi / 180) := by
          apply Real.cos_le_cos_of_nonneg_of_le_pi
          · have := Real.pi_pos; positivity
          · exact hang2
          · exact hang1
        have hinner_cos : ⟪x i, x j⟫ = Real.cos (InnerProductGeometry.angle (x i) (x j)) := by
          rw [InnerProductGeometry.cos_angle, hunit i, hunit j, mul_one, div_one]
        rw [hinner_cos]
        exact le_trans hcos_le hcos
    have hrow : ∀ i : Fin N, ∑ j : Fin N, f ⟪x i, x j⟫ ≤ f 1 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, f ⟪x i, x j⟫ ≤ 0 :=
        Finset.sum_nonpos (fun j hj => hoff i j (Finset.ne_of_mem_erase hj).symm)
      rw [hdiag i]
      linarith
    calc ∑ i : Fin N, ∑ j : Fin N, f ⟪x i, x j⟫
        ≤ ∑ _i : Fin N, f 1 := Finset.sum_le_sum (fun i _ => hrow i)
      _ = (N : ℝ) * f 1 := by simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hle : c 0 * (N : ℝ) ≤ f 1 := by nlinarith
  have hbound' : f 1 < (N : ℝ) * c 0 := hbound
  linarith

end LeapsInBounds.Proofs.TammesDelsarte
