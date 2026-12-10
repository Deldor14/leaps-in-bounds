module

public import LeapsInBounds.Statements.NonOverlappingCode
import LeapsInBounds.Proofs.NonOverlappingDecomposition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Blackburn (2026) non-asymptotic upper bounds for binary non-overlapping codes (`n = 18..35`)

Formalizes Section 3 of Simon R. Blackburn, *"An upper bound on non-overlapping codes"*
(arXiv:2611.21913, November 2026) in the binary case (`q = 2`, `n ≥ 4`), starting from
`NonOverlappingDecomposition.exists_lr_decomposition`:

1. Generating-polynomial identity `(1 - L(z))(1 - R(z)) = 1 - 2z + m z^n + T(z)`.
2. Normalization of `(L_{n-1}, R_{n-1})` so that `L(ρ) = 1`, `R(ρ) ≤ 1`, and
   `L_{n-1} = 0 ∨ R(ρ) = 1`.
3. Lemma 8: `1/2 < ρ ≤ n / (2(n - 1))`.
4. Lemma 9: `T(ρ) ≥ ((1 - ρ) / ρ) b - b^2 / (4 ρ^2)` where `b = ρ^n (L_{n-1} + R_{n-1})`.
5. Lemmas 10–11: `T(ρ) ≥ (ρ / 2) (m ρ^n - b)`.
6. Combined quadratic bound: `4(2 - ρ) u - u^2 ≤ 4(ρ^2 - 2ρ + 2)(2ρ - 1)` for `u = m ρ^n`.
7. Monotonicity reduction (via Bernoulli's inequality and bivariate monotonicity in `(ρ, w)`):
   evaluating a single rational inequality at `ρ_max = n / (2(n - 1))` certifies the exact
   floor of Blackburn's bound for each `n = 18..35`, strictly improving on Levenshtein (1970)
   for all 6 open lengths `n = 30..35`.
-/

namespace LeapsInBounds.Proofs.NonOverlappingBlackburn

open Finset Filter Topology LeapsInBounds.NonOverlappingCode
open LeapsInBounds.Proofs.NonOverlappingDecomposition

/-! ## Part 1: Generating polynomials and Equation (1) -/

private noncomputable def polyP (n : ℕ) (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n - 1), a i * z ^ i

private noncomputable def tailT (n : ℕ) (L R : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
    if n < i + j then L i * R j * z ^ (i + j) else 0

private noncomputable def totalM (n : ℕ) (L R : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (n - 1), L j * R (n - j)

/-- **Equation (1)**: `(1 - L(z))(1 - R(z)) = 1 - 2z + m z^n + T(z)`. -/
private theorem poly_identity {n : ℕ} (hn : 2 ≤ n) {L R : ℕ → ℝ}
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i = ∑ j ∈ Finset.Icc 1 (i - 1), L j * R (i - j))
    (z : ℝ) :
    (1 - polyP n L z) * (1 - polyP n R z) =
      1 - 2 * z + totalM n L R * z ^ n + tailT n L R z := by
  have hprod : polyP n L z * polyP n R z =
      ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1), L i * R j * z ^ (i + j) := by
    unfold polyP
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  -- Split product sum into (i + j < n), (i + j = n), and (n < i + j)
  have hsplit :
      (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1), L i * R j * z ^ (i + j)) =
      (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
        if i + j < n then L i * R j * z ^ (i + j) else 0) +
      (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
        if i + j = n then L i * R j * z ^ (i + j) else 0) +
      tailT n L R z := by
    unfold tailT
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | omega | ring
  -- Evaluate the i + j = n part
  have heq_n :
      (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
        if i + j = n then L i * R j * z ^ (i + j) else 0) =
      totalM n L R * z ^ n := by
    unfold totalM
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [Finset.sum_eq_single (n - i)]
    · have hadd : i + (n - i) = n := by omega
      simp [hadd]
    · intro j _ hne
      have : i + j ≠ n := by omega
      simp [this]
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_Icc]; omega
  -- Evaluate the i + j < n part by grouping on k = i + j ∈ Icc 2 (n - 1)
  have hlt_n :
      (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
        if i + j < n then L i * R j * z ^ (i + j) else 0) =
      ∑ k ∈ Finset.Icc 2 (n - 1), (L k + R k) * z ^ k := by
    have hgroup :
        (∑ k ∈ Finset.Icc 2 (n - 1), (L k + R k) * z ^ k) =
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
            if i + j = k then L i * R j * z ^ (i + j) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [hrec k hk.1 hk.2, Finset.sum_mul]
      have hsub :
          ∑ i ∈ Finset.Icc 1 (n - 1),
            (∑ j ∈ Finset.Icc 1 (n - 1), if i + j = k then L i * R j * z ^ (i + j) else 0) =
          ∑ i ∈ Finset.Icc 1 (n - 1),
            if i ≤ k - 1 then L i * R (k - i) * z ^ k else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        by_cases hik : i ≤ k - 1
        · simp only [hik, ↓reduceIte]; rw [Finset.sum_eq_single (k - i)]
          · have hadd : i + (k - i) = k := by omega
            simp [hadd]
          · intro j _ hne
            have : i + j ≠ k := by omega
            simp [this]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; omega
        · simp only [hik, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have : i + j ≠ k := by omega
          simp [this]
      rw [hsub, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    symm
    rw [hgroup, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hi hj
    by_cases hlt : i + j < n
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single (i + j)]
      · simp
      · intro k _ hne; simp [hne.symm]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; omega
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have : i + j ≠ k := by omega
      simp [this]
  -- Combine polyP n L z + polyP n R z = 2z + ∑_{k=2}^{n-1} (L k + R k) z^k
  have hsum_LR :
      polyP n L z + polyP n R z = 2 * z + ∑ k ∈ Finset.Icc 2 (n - 1), (L k + R k) * z ^ k := by
    unfold polyP
    rw [← Finset.sum_add_distrib]
    have hset : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (n - 1) := by simp
    rw [hset, Finset.sum_insert hnot, hL1, hR1, pow_one]
    have hcongr : ∑ k ∈ Finset.Icc 2 (n - 1), (L k * z ^ k + R k * z ^ k) =
        ∑ k ∈ Finset.Icc 2 (n - 1), (L k + R k) * z ^ k :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hcongr]; ring
  calc (1 - polyP n L z) * (1 - polyP n R z)
      = 1 - (polyP n L z + polyP n R z) + polyP n L z * polyP n R z := by ring
    _ = 1 - (2 * z + ∑ k ∈ Finset.Icc 2 (n - 1), (L k + R k) * z ^ k) +
        ((∑ k ∈ Finset.Icc 2 (n - 1), (L k + R k) * z ^ k) + totalM n L R * z ^ n + tailT n L R z) := by
        rw [hsum_LR, hprod, hsplit, heq_n, hlt_n]
    _ = 1 - 2 * z + totalM n L R * z ^ n + tailT n L R z := by ring

/-! ## Part 2: Monotonicity and normalized root existence -/

private theorem polyP_continuous (n : ℕ) (a : ℕ → ℝ) : Continuous (polyP n a) := by
  unfold polyP
  fun_prop

private theorem polyP_zero {n : ℕ} (a : ℕ → ℝ) : polyP n a 0 = 0 := by
  unfold polyP
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [zero_pow (by omega), mul_zero]

private theorem polyP_strictMono {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℝ}
    (ha1 : 0 < a 1) (ha_nn : ∀ i, 0 ≤ a i) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    polyP n a x < polyP n a y := by
  unfold polyP
  refine Finset.sum_lt_sum ?_ ?_
  · intro i hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le i) (ha_nn i)
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    simp only [pow_one]
    exact mul_lt_mul_of_pos_left hxy ha1

private theorem polyP_one_ge {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℝ}
    (ha1 : a 1 = 1) (ha_nn : ∀ i, 0 ≤ a i) : 1 ≤ polyP n a 1 := by
  unfold polyP
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hle := Finset.single_le_sum (f := fun i => a i * (1 : ℝ) ^ i)
    (fun i _ => mul_nonneg (ha_nn i) (by positivity)) hmem
  simpa [ha1] using hle

private theorem exists_polyP_root {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℝ}
    (ha1 : a 1 = 1) (ha_nn : ∀ i, 0 ≤ a i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ polyP n a ρ = 1 := by
  have hcont : ContinuousOn (polyP n a) (Set.Icc 0 1) := (polyP_continuous n a).continuousOn
  have h0 : polyP n a 0 = 0 := polyP_zero a
  have h1 : 1 ≤ polyP n a 1 := polyP_one_ge hn ha1 ha_nn
  have hmem : (1 : ℝ) ∈ Set.Icc (polyP n a 0) (polyP n a 1) := ⟨by linarith, h1⟩
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hρ_pos : 0 < ρ := by
    by_contra hle
    have hρ0 : ρ = 0 := le_antisymm (not_lt.mp hle) hρ_mem.1
    rw [hρ0, h0] at hρ_eq; linarith
  exact ⟨ρ, hρ_pos, hρ_mem.2, hρ_eq⟩

/-- Swap symmetry for `∑ j ∈ Icc 1 (m - 1), L j * R (m - j)`. -/
private theorem swap_real_sum (L R : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (m - 1), R j * L (m - j) =
      ∑ j ∈ Finset.Icc 1 (m - 1), L j * R (m - j) := by
  refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Icc] at hj1 hj2; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨m - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hsub : m - (m - j) = j := by omega
    rw [hsub, mul_comm]

/-- Normalization of `(L_{n-1}, R_{n-1})` (Section 3 of Blackburn 2026):
preserves `m = totalM n L R`, `L_1 = R_1 = 1`, non-negativity, and all recurrences,
while guaranteeing `0 < ρ ≤ 1`, `polyP n L' ρ = 1`, `polyP n R' ρ ≤ 1`, and
`L' (n - 1) = 0 ∨ polyP n R' ρ = 1`. -/
private theorem exists_normalized_root {n : ℕ} (hn : 4 ≤ n) {L R : ℕ → ℝ}
    (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i = ∑ j ∈ Finset.Icc 1 (i - 1), L j * R (i - j)) :
    ∃ L' R' : ℕ → ℝ, ∃ ρ : ℝ,
      (∀ i, 0 ≤ L' i) ∧ (∀ i, 0 ≤ R' i) ∧
      L' 1 = 1 ∧ R' 1 = 1 ∧
      (∀ i, 2 ≤ i → i ≤ n - 1 → L' i + R' i = ∑ j ∈ Finset.Icc 1 (i - 1), L' j * R' (i - j)) ∧
      totalM n L' R' = totalM n L R ∧
      0 < ρ ∧ ρ ≤ 1 ∧ polyP n L' ρ = 1 ∧ polyP n R' ρ ≤ 1 ∧
      (L' (n - 1) = 0 ∨ polyP n R' ρ = 1) := by
  -- Roots of the truncated polynomials of degree n - 2
  obtain ⟨ρ0, hρ0_pos, hρ0_le, hρ0_eq⟩ := exists_polyP_root (n := n - 1) (by omega) hL1 hL_nn
  obtain ⟨ρ1, hρ1_pos, hρ1_le, hρ1_eq⟩ := exists_polyP_root (n := n - 1) (by omega) hR1 hR_nn
  -- Helper: given A, B with truncated roots rA ≤ rB, build normalized A', B', ρ
  suffices hbuild : ∀ (A B : ℕ → ℝ) (rA rB : ℝ),
      (∀ i, 0 ≤ A i) → (∀ i, 0 ≤ B i) → A 1 = 1 → B 1 = 1 →
      (∀ i, 2 ≤ i → i ≤ n - 1 → A i + B i = ∑ j ∈ Finset.Icc 1 (i - 1), A j * B (i - j)) →
      0 < rA → rA ≤ 1 → polyP (n - 1) A rA = 1 →
      0 < rB → rB ≤ 1 → polyP (n - 1) B rB = 1 →
      rA ≤ rB →
      ∃ L' R' : ℕ → ℝ, ∃ ρ : ℝ,
        (∀ i, 0 ≤ L' i) ∧ (∀ i, 0 ≤ R' i) ∧
        L' 1 = 1 ∧ R' 1 = 1 ∧
        (∀ i, 2 ≤ i → i ≤ n - 1 → L' i + R' i = ∑ j ∈ Finset.Icc 1 (i - 1), L' j * R' (i - j)) ∧
        totalM n L' R' = totalM n A B ∧
        0 < ρ ∧ ρ ≤ 1 ∧ polyP n L' ρ = 1 ∧ polyP n R' ρ ≤ 1 ∧
        (L' (n - 1) = 0 ∨ polyP n R' ρ = 1) by
    rcases le_total ρ0 ρ1 with hle | hle
    · exact hbuild L R ρ0 ρ1 hL_nn hR_nn hL1 hR1 hrec hρ0_pos hρ0_le hρ0_eq hρ1_pos hρ1_le hρ1_eq hle
    · have hrec_sw : ∀ i, 2 ≤ i → i ≤ n - 1 →
          R i + L i = ∑ j ∈ Finset.Icc 1 (i - 1), R j * L (i - j) := by
        intro i hi1 hi2; rw [add_comm, swap_real_sum]; exact hrec i hi1 hi2
      obtain ⟨L', R', ρ, h1, h2, h3, h4, h5, hM, h7, h8, h9, h10, h11⟩ :=
        hbuild R L ρ1 ρ0 hR_nn hL_nn hR1 hL1 hrec_sw hρ1_pos hρ1_le hρ1_eq hρ0_pos hρ0_le hρ0_eq hle
      refine ⟨L', R', ρ, h1, h2, h3, h4, h5, ?_, h7, h8, h9, h10, h11⟩
      rw [hM]; exact swap_real_sum L R n
  intro A B rA rB hA_nn hB_nn hA1 hB1 hrecAB hrA_pos hrA_le hrA_eq hrB_pos hrB_le hrB_eq hrAB
  set S := A (n - 1) + B (n - 1)
  have hS_nn : 0 ≤ S := add_nonneg (hA_nn _) (hB_nn _)
  -- Helper: polyP n f z = polyP (n - 1) f z + f (n - 1) * z ^ (n - 1)
  have hpoly_split : ∀ (f : ℕ → ℝ) (z : ℝ),
      polyP n f z = polyP (n - 1) f z + f (n - 1) * z ^ (n - 1) := by
    intro f z
    unfold polyP
    have hset : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 1 - 1)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : n - 1 ∉ Finset.Icc 1 (n - 1 - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot, add_comm]
  -- Helper: replacing only index (n - 1) while preserving sum S preserves recurrences & totalM
  have hreplace_ok : ∀ (aLast bLast : ℝ), 0 ≤ aLast → 0 ≤ bLast → aLast + bLast = S →
      let L' := fun i => if i = n - 1 then aLast else A i
      let R' := fun i => if i = n - 1 then bLast else B i
      (∀ i, 0 ≤ L' i) ∧ (∀ i, 0 ≤ R' i) ∧ L' 1 = 1 ∧ R' 1 = 1 ∧
      (∀ i, 2 ≤ i → i ≤ n - 1 → L' i + R' i = ∑ j ∈ Finset.Icc 1 (i - 1), L' j * R' (i - j)) ∧
      totalM n L' R' = totalM n A B ∧
      polyP (n - 1) L' = polyP (n - 1) A ∧ polyP (n - 1) R' = polyP (n - 1) B := by
    intro aLast bLast haL hbL habS
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp; split_ifs <;> [exact haL; exact hA_nn i]
    · intro i; dsimp; split_ifs <;> [exact hbL; exact hB_nn i]
    · dsimp; simp only [show (1 : ℕ) ≠ n - 1 by omega, ↓reduceIte]; exact hA1
    · dsimp; simp only [show (1 : ℕ) ≠ n - 1 by omega, ↓reduceIte]; exact hB1
    · intro i hi1 hi2
      have hsum_eq : ∑ j ∈ Finset.Icc 1 (i - 1),
          (if j = n - 1 then aLast else A j) * (if i - j = n - 1 then bLast else B (i - j)) =
          ∑ j ∈ Finset.Icc 1 (i - 1), A j * B (i - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        simp only [show j ≠ n - 1 by omega, show i - j ≠ n - 1 by omega, ↓reduceIte]
      dsimp only
      rw [hsum_eq]
      by_cases hi : i = n - 1
      · subst hi; simp only [↓reduceIte]; rw [habS]; exact hrecAB (n - 1) (by omega) le_rfl
      · simp only [hi, ↓reduceIte]; exact hrecAB i hi1 hi2
    · unfold totalM
      have hset : Finset.Icc 1 (n - 1) = insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot1 : (1 : ℕ) ∉ insert (n - 1) (Finset.Icc 2 (n - 2)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : n - 1 ∉ Finset.Icc 2 (n - 2) := by simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        Finset.sum_insert hnot1, Finset.sum_insert hnot2]
      have hmid : ∑ j ∈ Finset.Icc 2 (n - 2),
          (if j = n - 1 then aLast else A j) * (if n - j = n - 1 then bLast else B (n - j)) =
          ∑ j ∈ Finset.Icc 2 (n - 2), A j * B (n - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        simp only [show j ≠ n - 1 by omega, show n - j ≠ n - 1 by omega, ↓reduceIte]
      have hsub1 : n - (n - 1) = 1 := by omega
      dsimp only
      rw [hmid, hsub1]
      simp only [show (1 : ℕ) ≠ n - 1 by omega, ↓reduceIte, hA1, hB1]
      linarith [habS]
    · funext z; unfold polyP
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi; dsimp only; simp only [show i ≠ n - 1 by omega, ↓reduceIte]
    · funext z; unfold polyP
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi; dsimp only; simp only [show i ≠ n - 1 by omega, ↓reduceIte]
  by_cases hcase : polyP (n - 1) B rA + S * rA ^ (n - 1) ≤ 1
  · -- Case A: Set L'(n - 1) = 0, R'(n - 1) = S, ρ = rA
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hreplace_ok 0 S le_rfl hS_nn (by ring)
    refine ⟨_, _, rA, h1, h2, h3, h4, h5, h6, hrA_pos, hrA_le, ?_, ?_, Or.inl (by simp)⟩
    · rw [hpoly_split, h7]; simp [hrA_eq]
    · rw [hpoly_split, h8]; simpa using hcase
  · -- Case B: polyP (n - 1) B rA + S * rA^(n-1) > 1
    push Not at hcase
    let F : ℝ → ℝ := fun z => polyP (n - 1) A z + polyP (n - 1) B z + S * z ^ (n - 1)
    have hF_cont : ContinuousOn F (Set.Icc 0 rA) :=
      ((polyP_continuous (n - 1) A).add (polyP_continuous (n - 1) B) |>.add
        (continuous_const.mul (continuous_pow (n - 1)))).continuousOn
    have hF0 : F 0 = 0 := by
      simp [F, polyP_zero, zero_pow (by omega : n - 1 ≠ 0)]
    have hFrA : 2 < F rA := by
      dsimp [F]; linarith [hrA_eq, hcase]
    have hmem2 : (2 : ℝ) ∈ Set.Icc (F 0) (F rA) := ⟨by linarith, hFrA.le⟩
    obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc hrA_pos.le hF_cont hmem2
    have hρ_pos : 0 < ρ := by
      by_contra hle
      have hρ0 : ρ = 0 := le_antisymm (not_lt.mp hle) hρ_mem.1
      rw [hρ0, hF0] at hρ_eq; linarith
    have hρ_lt_rA : ρ < rA := by
      by_contra hge
      have hρeq : ρ = rA := le_antisymm hρ_mem.2 (not_lt.mp hge)
      rw [hρeq] at hρ_eq; linarith
    have hLA_lt : polyP (n - 1) A ρ < 1 := by
      rw [← hrA_eq]
      exact polyP_strictMono (by omega) (by linarith) hA_nn hρ_pos.le hρ_lt_rA
    have hLB_lt : polyP (n - 1) B ρ < 1 := by
      rw [← hrB_eq]
      exact polyP_strictMono (by omega) (by linarith) hB_nn hρ_pos.le (lt_of_lt_of_le hρ_lt_rA hrAB)
    have hpow_pos : 0 < ρ ^ (n - 1) := pow_pos hρ_pos (n - 1)
    let aLast := (1 - polyP (n - 1) A ρ) / ρ ^ (n - 1)
    let bLast := (1 - polyP (n - 1) B ρ) / ρ ^ (n - 1)
    have haL_nn : 0 ≤ aLast := div_nonneg (by linarith) hpow_pos.le
    have hbL_nn : 0 ≤ bLast := div_nonneg (by linarith) hpow_pos.le
    have habS : aLast + bLast = S := by
      dsimp [aLast, bLast]
      rw [← add_div, div_eq_iff hpow_pos.ne']
      dsimp [F] at hρ_eq
      linarith
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hreplace_ok aLast bLast haL_nn hbL_nn habS
    have hLρ : polyP n (fun i => if i = n - 1 then aLast else A i) ρ = 1 := by
      rw [hpoly_split, h7]
      simp only [ite_true, aLast, div_mul_cancel₀ _ hpow_pos.ne']
      ring
    have hRρ : polyP n (fun i => if i = n - 1 then bLast else B i) ρ = 1 := by
      rw [hpoly_split, h8]
      simp only [ite_true, bLast, div_mul_cancel₀ _ hpow_pos.ne']
      ring
    exact ⟨_, _, ρ, h1, h2, h3, h4, h5, h6, hρ_pos, hρ_lt_rA.le.trans hrA_le,
      hLρ, hRρ.le, Or.inr hRρ⟩

/-! ## Part 3: Lemma 8 (`1/2 < ρ ≤ n / (2(n - 1))`) -/

private theorem tailT_nonneg (n : ℕ) {L R : ℕ → ℝ} (hL : ∀ i, 0 ≤ L i) (hR : ∀ i, 0 ≤ R i)
    {z : ℝ} (hz : 0 ≤ z) : 0 ≤ tailT n L R z := by
  unfold tailT
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (hL i) (hR j)) (pow_nonneg hz _)
  · exact le_rfl

/-- **Lemma 8 (Blackburn 2026)**: `1 / 2 < ρ` and `ρ ≤ n / (2(n - 1))`. -/
private theorem lemma8 {n : ℕ} (hn : 4 ≤ n) {L R : ℕ → ℝ}
    (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i = ∑ j ∈ Finset.Icc 1 (i - 1), L j * R (i - j))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hLρ : polyP n L ρ = 1) (hRρ : polyP n R ρ ≤ 1)
    (hm_pos : 0 < totalM n L R) :
    (1 : ℝ) / 2 < ρ ∧ ρ ≤ (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
  have hid_ρ : totalM n L R * ρ ^ n + tailT n L R ρ = 2 * ρ - 1 := by
    have h := poly_identity (by omega) hL1 hR1 hrec ρ
    rw [hLρ] at h; linarith
  have hρ_gt : (1 : ℝ) / 2 < ρ := by
    have hT_nn := tailT_nonneg n hL_nn hR_nn hρ_pos.le
    have hpow_pos : 0 < totalM n L R * ρ ^ n := mul_pos hm_pos (pow_pos hρ_pos n)
    linarith
  refine ⟨hρ_gt, ?_⟩
  -- Prove ρ ≤ n / (2(n - 1)), equivalently (n : ℝ) * (2 * ρ - 1) ≤ 2 * ρ
  have hden_pos : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [le_div_iff₀ hden_pos]
  -- Define g(z) = n * m * z^(n-1) + ∑_{i+j > n} n * L_i R_j z^(i+j-1)
  let g : ℝ → ℝ := fun z =>
    (n : ℝ) * totalM n L R * z ^ (n - 1) +
    ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
      if n < i + j then (n : ℝ) * L i * R j * z ^ (i + j - 1) else 0
  -- For any 0 < z < ρ, g(z) ≤ 2 via difference quotient of (1 - L(z))(1 - R(z)) ≥ 0
  have hg_le : ∀ z : ℝ, 0 < z → z < ρ → g z ≤ 2 := by
    intro z hz_pos hz_lt
    have hLz_lt : polyP n L z < 1 := by
      rw [← hLρ]
      exact polyP_strictMono (by omega) (by linarith) hL_nn hz_pos.le hz_lt
    have hRz_lt : polyP n R z < 1 := by
      have := polyP_strictMono (n := n) (by omega) (by linarith) hR_nn hz_pos.le hz_lt
      linarith
    have hprod_nn : 0 ≤ (1 - polyP n L z) * (1 - polyP n R z) :=
      mul_nonneg (by linarith) (by linarith)
    have hid_z := poly_identity (by omega) hL1 hR1 hrec z
    have hdiff : totalM n L R * (ρ ^ n - z ^ n) + (tailT n L R ρ - tailT n L R z) ≤ 2 * (ρ - z) := by
      linarith
    -- Helper: for k ≥ n and 0 < z < ρ, n * z^(k - 1) * (ρ - z) ≤ ρ^k - z^k
    have hpow_lb : ∀ k : ℕ, n ≤ k → (n : ℝ) * z ^ (k - 1) * (ρ - z) ≤ ρ ^ k - z ^ k := by
      intro k hk
      have hgeom : ρ ^ k - z ^ k = (ρ - z) * ∑ s ∈ Finset.range k, ρ ^ s * z ^ (k - 1 - s) := by
        have := geom_sum₂_mul ρ z k
        linarith
      rw [hgeom]
      have hsum_lb : (k : ℝ) * z ^ (k - 1) ≤ ∑ s ∈ Finset.range k, ρ ^ s * z ^ (k - 1 - s) := by
        calc (k : ℝ) * z ^ (k - 1)
            = ∑ _s ∈ Finset.range k, z ^ (k - 1) := by simp
          _ ≤ ∑ s ∈ Finset.range k, ρ ^ s * z ^ (k - 1 - s) := by
              refine Finset.sum_le_sum fun s hs => ?_
              rw [Finset.mem_range] at hs
              have hpow_eq : z ^ (k - 1) = z ^ s * z ^ (k - 1 - s) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow_eq]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz_pos.le hz_lt.le s) (pow_nonneg hz_pos.le _)
      have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : (n : ℝ) * z ^ (k - 1) ≤ ∑ s ∈ Finset.range k, ρ ^ s * z ^ (k - 1 - s) :=
        le_trans (mul_le_mul_of_nonneg_right hnk (pow_nonneg hz_pos.le _)) hsum_lb
      nlinarith
    have hm_lb : (n : ℝ) * totalM n L R * z ^ (n - 1) * (ρ - z) ≤ totalM n L R * (ρ ^ n - z ^ n) := by
      have := mul_le_mul_of_nonneg_left (hpow_lb n le_rfl) hm_pos.le
      linarith
    have hT_lb : (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
        if n < i + j then (n : ℝ) * L i * R j * z ^ (i + j - 1) else 0) * (ρ - z) ≤
        tailT n L R ρ - tailT n L R z := by
      unfold tailT
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · have h1 := hpow_lb (i + j) (by omega)
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hL_nn i) (hR_nn j))
        linarith
      · simp
    have hcomb : g z * (ρ - z) ≤ 2 * (ρ - z) := by
      dsimp [g]; linarith
    exact le_of_mul_le_mul_right hcomb (sub_pos.mpr hz_lt)
  -- By continuity of g, g(ρ) ≤ 2
  have hg_cont : Continuous g := by
    have hgeq : g = fun z =>
        (n : ℝ) * totalM n L R * z ^ (n - 1) +
        ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
          (if n < i + j then (n : ℝ) * L i * R j else 0) * z ^ (i + j - 1) := by
      funext z; dsimp [g]; congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hgeq]
    fun_prop
  have hg_ρ : g ρ ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hten : Tendsto g (𝓝 ρ) (𝓝 (g ρ)) := hg_cont.tendsto ρ
    have hev : ∀ᶠ z in 𝓝 ρ, 2 < g z := hten.eventually (Ioi_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := hev
    let z := ρ - min (ε / 2) (ρ / 2)
    have hz_pos : 0 < z := by
      have : min (ε / 2) (ρ / 2) ≤ ρ / 2 := min_le_right _ _
      linarith
    have hz_lt : z < ρ := by
      have : 0 < min (ε / 2) (ρ / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hdist : dist z ρ < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : min (ε / 2) (ρ / 2) ≤ ε / 2 := min_le_left _ _
      linarith
    have h2lt : 2 < g z := hε hdist
    have hle2 : g z ≤ 2 := hg_le z hz_pos hz_lt
    linarith
  -- Multiply g(ρ) ≤ 2 by ρ > 0: g(ρ) * ρ = n * (m * ρ^n + T(ρ)) = n * (2ρ - 1)
  have hg_mul : g ρ * ρ = (n : ℝ) * (2 * ρ - 1) := by
    rw [← hid_ρ]
    dsimp [g]
    unfold tailT
    rw [add_mul, Finset.sum_mul, mul_add]
    have h1 : (n : ℝ) * totalM n L R * ρ ^ (n - 1) * ρ = (n : ℝ) * (totalM n L R * ρ ^ n) := by
      have hp : ρ ^ (n - 1) * ρ = ρ ^ n := by
        rw [← pow_succ]; congr 1; omega
      calc (n : ℝ) * totalM n L R * ρ ^ (n - 1) * ρ
          = (n : ℝ) * totalM n L R * (ρ ^ (n - 1) * ρ) := by ring
        _ = (n : ℝ) * (totalM n L R * ρ ^ n) := by rw [hp]; ring
    rw [h1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · have hp : ρ ^ (i + j - 1) * ρ = ρ ^ (i + j) := by
        rw [← pow_succ]; congr 1; omega
      calc (n : ℝ) * L i * R j * ρ ^ (i + j - 1) * ρ
          = (n : ℝ) * L i * R j * (ρ ^ (i + j - 1) * ρ) := by ring
        _ = (n : ℝ) * (L i * R j * ρ ^ (i + j)) := by rw [hp]; ring
    · ring
  have hmul : (n : ℝ) * (2 * ρ - 1) ≤ 2 * ρ := by
    rw [← hg_mul]
    exact mul_le_mul_of_nonneg_right hg_ρ hρ_pos.le
  linarith

/-! ## Part 4: Lemma 9 (`T(ρ) ≥ ((1 - ρ) / ρ) b - b^2 / (4 ρ^2)`) -/

/-- **Lemma 9 (Blackburn 2026)**: with `b = ρ^n * (L (n - 1) + R (n - 1))`,
if `L (n - 1) = 0 ∨ polyP n R ρ = 1`, then `tailT n L R ρ ≥ ((1 - ρ) / ρ) * b - b^2 / (4 * ρ^2)`. -/
private theorem lemma9 {n : ℕ} (hn : 4 ≤ n) {L R : ℕ → ℝ}
    (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hLρ : polyP n L ρ = 1)
    (hnorm : L (n - 1) = 0 ∨ polyP n R ρ = 1) :
    let b := ρ ^ n * (L (n - 1) + R (n - 1))
    ((1 - ρ) / ρ) * b - b ^ 2 / (4 * ρ ^ 2) ≤ tailT n L R ρ := by
  intro b
  -- Sum of terms in tailT with i = n - 1 or j = n - 1
  have hsub :
      L (n - 1) * ρ ^ (n - 1) * (polyP n R ρ - ρ) +
      R (n - 1) * ρ ^ (n - 1) * (polyP n L ρ - ρ) -
      L (n - 1) * R (n - 1) * ρ ^ (2 * n - 2) ≤ tailT n L R ρ := by
    -- Lower bound tailT by keeping only pairs with i = n - 1 or j = n - 1
    have hge :
        (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
          if (i = n - 1 ∨ j = n - 1) ∧ n < i + j then L i * R j * ρ ^ (i + j) else 0) ≤
        tailT n L R ρ := by
      unfold tailT
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 h1.2
      · exact mul_nonneg (mul_nonneg (hL_nn i) (hR_nn j)) (pow_nonneg hρ_pos.le _)
      · exact le_rfl
    -- Evaluate the restricted sum by inclusion-exclusion on (i = n - 1) and (j = n - 1)
    have hie :
        (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
          if (i = n - 1 ∨ j = n - 1) ∧ n < i + j then L i * R j * ρ ^ (i + j) else 0) =
        (∑ j ∈ Finset.Icc 2 (n - 1), L (n - 1) * R j * ρ ^ (n - 1 + j)) +
        (∑ i ∈ Finset.Icc 2 (n - 1), L i * R (n - 1) * ρ ^ (i + (n - 1))) -
        L (n - 1) * R (n - 1) * ρ ^ (2 * n - 2) := by
      have hterm :
          (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
            if (i = n - 1 ∨ j = n - 1) ∧ n < i + j then L i * R j * ρ ^ (i + j) else 0) =
          (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
            if i = n - 1 ∧ 2 ≤ j then L i * R j * ρ ^ (i + j) else 0) +
          (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
            if j = n - 1 ∧ 2 ≤ i then L i * R j * ρ ^ (i + j) else 0) -
          (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
            if i = n - 1 ∧ j = n - 1 then L i * R j * ρ ^ (i + j) else 0) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hi hj
        by_cases hi' : i = n - 1 <;> by_cases hj' : j = n - 1
        · subst hi'; subst hj'
          have h2 : 2 ≤ n - 1 := by omega
          have hlt : n < (n - 1) + (n - 1) := by omega
          simp [h2, hlt]
        · subst hi'
          by_cases hj2 : 2 ≤ j
          · have hlt : n < (n - 1) + j := by omega
            simp [hj', hj2, hlt]
          · have hlt : ¬ n < (n - 1) + j := by omega
            simp [hj', hj2, hlt]
        · subst hj'
          by_cases hi2 : 2 ≤ i
          · have hlt : n < i + (n - 1) := by omega
            simp [hi', hi2, hlt]
          · have hlt : ¬ n < i + (n - 1) := by omega
            simp [hi', hi2, hlt]
        · simp [hi', hj']
      rw [hterm]
      have hs1 :
          (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
            if i = n - 1 ∧ 2 ≤ j then L i * R j * ρ ^ (i + j) else 0) =
          ∑ j ∈ Finset.Icc 2 (n - 1), L (n - 1) * R j * ρ ^ (n - 1 + j) := by
        rw [Finset.sum_eq_single (n - 1)]
        · simp only [true_and, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro i _ hne; exact Finset.sum_eq_zero fun j _ => by simp [hne]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; omega
      have hs2 :
          (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
            if j = n - 1 ∧ 2 ≤ i then L i * R j * ρ ^ (i + j) else 0) =
          ∑ i ∈ Finset.Icc 2 (n - 1), L i * R (n - 1) * ρ ^ (i + (n - 1)) := by
        rw [Finset.sum_comm, Finset.sum_eq_single (n - 1)]
        · simp only [true_and, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro j _ hne; exact Finset.sum_eq_zero fun i _ => by simp [hne]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; omega
      have hs3 :
          (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
            if i = n - 1 ∧ j = n - 1 then L i * R j * ρ ^ (i + j) else 0) =
          L (n - 1) * R (n - 1) * ρ ^ (2 * n - 2) := by
        rw [Finset.sum_eq_single (n - 1)]
        · rw [Finset.sum_eq_single (n - 1)]
          · have h2n : n - 1 + (n - 1) = 2 * n - 2 := by omega
            simp [h2n]
          · intro j _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
        · intro i _ hne; exact Finset.sum_eq_zero fun j _ => by simp [hne]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
      rw [hs1, hs2, hs3]
    have hpoly_sub : ∀ (a : ℕ → ℝ), a 1 = 1 →
        ∑ j ∈ Finset.Icc 2 (n - 1), a j * ρ ^ j = polyP n a ρ - ρ := by
      intro a ha1
      unfold polyP
      have hset : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 (n - 1) := by simp
      rw [hset, Finset.sum_insert hnot, ha1, pow_one, one_mul]; ring
    have hf1 : ∑ j ∈ Finset.Icc 2 (n - 1), L (n - 1) * R j * ρ ^ (n - 1 + j) =
        L (n - 1) * ρ ^ (n - 1) * (polyP n R ρ - ρ) := by
      rw [← hpoly_sub R hR1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    have hf2 : ∑ i ∈ Finset.Icc 2 (n - 1), L i * R (n - 1) * ρ ^ (i + (n - 1)) =
        R (n - 1) * ρ ^ (n - 1) * (polyP n L ρ - ρ) := by
      rw [← hpoly_sub L hL1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]; ring
    rw [hie, hf1, hf2] at hge
    exact hge
  -- Now finish both cases (L (n - 1) = 0 or polyP n R ρ = 1)
  have hpow_n : ρ ^ n = ρ ^ (n - 1) * ρ := by
    rw [← pow_succ]; congr 1; omega
  have hpow_2n : ρ ^ (2 * n - 2) = (ρ ^ (n - 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  rcases hnorm with hL0 | hR1_eq
  · -- Case 1: L (n - 1) = 0
    have h1 : ((1 - ρ) / ρ) * b = R (n - 1) * ρ ^ (n - 1) * (1 - ρ) := by
      dsimp [b]; rw [hL0, zero_add, hpow_n]; field_simp [hρ_pos.ne']
    have h2 : 0 ≤ b ^ 2 / (4 * ρ ^ 2) := by positivity
    rw [hL0, hLρ] at hsub
    simp only [zero_mul, zero_add, sub_zero] at hsub
    linarith
  · -- Case 2: polyP n R ρ = 1
    rw [hLρ, hR1_eq] at hsub
    have h1 : ((1 - ρ) / ρ) * b =
        L (n - 1) * ρ ^ (n - 1) * (1 - ρ) + R (n - 1) * ρ ^ (n - 1) * (1 - ρ) := by
      dsimp [b]; rw [hpow_n]; field_simp [hρ_pos.ne']
    have h2 : L (n - 1) * R (n - 1) * ρ ^ (2 * n - 2) ≤ b ^ 2 / (4 * ρ ^ 2) := by
      dsimp [b]
      rw [hpow_n, hpow_2n]
      have hsq : 0 ≤ (L (n - 1) - R (n - 1)) ^ 2 * (ρ ^ (n - 1)) ^ 2 := by positivity
      have h4 : 0 < 4 * ρ ^ 2 := by positivity
      rw [le_div_iff₀ h4]
      nlinarith
    linarith

/-! ## Part 5: Lemmas 10 and 11 (`T(ρ) ≥ (ρ / 2) * (m ρ^n - b)`) -/

/-- **Lemma 10 (Blackburn 2026)**: For `v, v', w, w' ∈ ℝ_{≥ 0}^2` with `ρ ≥ 1/2`,
`v1' + v2' ≥ ρ(v1 + v2)`, and `w1' + w2' ≥ ρ(w1 + w2)`,
`Q(v', w) + Q(v, w') + 2 Q(v', w') ≥ ρ Q(v, w)` where `Q(a, b) = a1 b2 + a2 b1`. -/
private theorem lemma10 {ρ v1 v2 vp1 vp2 w1 w2 wp1 wp2 : ℝ}
    (hρ : (1 : ℝ) / 2 ≤ ρ)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hvp1 : 0 ≤ vp1) (hvp2 : 0 ≤ vp2)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hwp1 : 0 ≤ wp1) (hwp2 : 0 ≤ wp2)
    (hv : ρ * (v1 + v2) ≤ vp1 + vp2) (hw : ρ * (w1 + w2) ≤ wp1 + wp2) :
    ρ * (v1 * w2 + v2 * w1) ≤
      (vp1 * w2 + vp2 * w1) + (v1 * wp2 + v2 * wp1) + 2 * (vp1 * wp2 + vp2 * wp1) := by
  have hρ_pos : 0 < ρ := by linarith
  -- Case 1: v1 + v2 = 0 or w1 + w2 = 0 -> LHS = 0 ≤ RHS
  by_cases hsv : v1 + v2 = 0
  · have hv10 : v1 = 0 := by linarith
    have hv20 : v2 = 0 := by linarith
    subst hv10; subst hv20; simp; positivity
  by_cases hsw : w1 + w2 = 0
  · have hw10 : w1 = 0 := by linarith
    have hw20 : w2 = 0 := by linarith
    subst hw10; subst hw20; simp; positivity
  have hsv_pos : 0 < v1 + v2 := lt_of_le_of_ne (by linarith) (Ne.symm hsv)
  have hsw_pos : 0 < w1 + w2 := lt_of_le_of_ne (by linarith) (Ne.symm hsw)
  have hsvp_pos : 0 < vp1 + vp2 := lt_of_lt_of_le (mul_pos hρ_pos hsv_pos) hv
  have hswp_pos : 0 < wp1 + wp2 := lt_of_lt_of_le (mul_pos hρ_pos hsw_pos) hw
  -- Scale v', w' down to u', z' with u1' + u2' = ρ(v1 + v2) and z1' + z2' = ρ(w1 + w2)
  let sv := ρ * (v1 + v2) / (vp1 + vp2)
  let sw := ρ * (w1 + w2) / (wp1 + wp2)
  have hsv_le1 : sv ≤ 1 := (div_le_one hsvp_pos).mpr hv
  have hsw_le1 : sw ≤ 1 := (div_le_one hswp_pos).mpr hw
  have hsv_nn : 0 ≤ sv := div_nonneg (mul_nonneg hρ_pos.le hsv_pos.le) hsvp_pos.le
  have hsw_nn : 0 ≤ sw := div_nonneg (mul_nonneg hρ_pos.le hsw_pos.le) hswp_pos.le
  let u1 := sv * vp1
  let u2 := sv * vp2
  let z1 := sw * wp1
  let z2 := sw * wp2
  have hu1_nn : 0 ≤ u1 := mul_nonneg hsv_nn hvp1
  have hu2_nn : 0 ≤ u2 := mul_nonneg hsv_nn hvp2
  have hz1_nn : 0 ≤ z1 := mul_nonneg hsw_nn hwp1
  have hz2_nn : 0 ≤ z2 := mul_nonneg hsw_nn hwp2
  have hu1_le : u1 ≤ vp1 := by nlinarith
  have hu2_le : u2 ≤ vp2 := by nlinarith
  have hz1_le : z1 ≤ wp1 := by nlinarith
  have hz2_le : z2 ≤ wp2 := by nlinarith
  have hu_sum : u1 + u2 = ρ * (v1 + v2) := by
    dsimp [u1, u2, sv]; rw [← mul_add, div_mul_cancel₀ _ hsvp_pos.ne']
  have hz_sum : z1 + z2 = ρ * (w1 + w2) := by
    dsimp [z1, z2, sw]; rw [← mul_add, div_mul_cancel₀ _ hswp_pos.ne']
  -- Exact corner convex combination identity for (u1 + u2)(z1 + z2) * (RHS(u, z) - LHS)
  have hpos_prod : 0 < (u1 + u2) * (z1 + z2) := by
    rw [hu_sum, hz_sum]; exact mul_pos (mul_pos hρ_pos hsv_pos) (mul_pos hρ_pos hsw_pos)
  have hcorner :
      (u1 + u2) * (z1 + z2) *
        ((u1 * w2 + u2 * w1) + (v1 * z2 + v2 * z1) + 2 * (u1 * z2 + u2 * z1) -
          ρ * (v1 * w2 + v2 * w1)) =
      u2 * z2 * (2 * ρ * v1 * w1) +
      u2 * z1 * (ρ * ((2 * ρ - 1) * v1 * w2 + (2 * ρ + 1) * (v1 * w1 + v2 * w1 + v2 * w2))) +
      u1 * z2 * (ρ * ((2 * ρ - 1) * v2 * w1 + (2 * ρ + 1) * (v1 * w1 + v1 * w2 + v2 * w2))) +
      u1 * z1 * (2 * ρ * v2 * w2) := by
    have hu2_eq : u2 = ρ * (v1 + v2) - u1 := by linarith
    have hz2_eq : z2 = ρ * (w1 + w2) - z1 := by linarith
    rw [hu2_eq, hz2_eq]; ring
  have hcorner_nn :
      0 ≤ (u1 + u2) * (z1 + z2) *
        ((u1 * w2 + u2 * w1) + (v1 * z2 + v2 * z1) + 2 * (u1 * z2 + u2 * z1) -
          ρ * (v1 * w2 + v2 * w1)) := by
    rw [hcorner]
    have h2ρ : 0 ≤ 2 * ρ - 1 := by linarith
    have h2ρp : 0 ≤ 2 * ρ + 1 := by linarith
    positivity
  have hcore :
      ρ * (v1 * w2 + v2 * w1) ≤
        (u1 * w2 + u2 * w1) + (v1 * z2 + v2 * z1) + 2 * (u1 * z2 + u2 * z1) := by
    have := nonneg_of_mul_nonneg_right hcorner_nn hpos_prod
    linarith
  have hmono :
      (u1 * w2 + u2 * w1) + (v1 * z2 + v2 * z1) + 2 * (u1 * z2 + u2 * z1) ≤
        (vp1 * w2 + vp2 * w1) + (v1 * wp2 + v2 * wp1) + 2 * (vp1 * wp2 + vp2 * wp1) := by
    nlinarith
  exact le_trans hcore hmono

/-- **Lemma 11 (Blackburn 2026)**: `tailT n L R ρ ≥ (ρ / 2) * (m * ρ^n - b)`. -/
private theorem lemma11 {n : ℕ} (hn : 4 ≤ n) {L R : ℕ → ℝ}
    (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i = ∑ j ∈ Finset.Icc 1 (i - 1), L j * R (i - j))
    {ρ : ℝ} (hρ : (1 : ℝ) / 2 ≤ ρ) :
    let b := ρ ^ n * (L (n - 1) + R (n - 1))
    (ρ / 2) * (totalM n L R * ρ ^ n - b) ≤ tailT n L R ρ := by
  intro b
  have hρ_pos : 0 < ρ := by linarith
  -- Growth inequality: (L (i + 1) + R (i + 1)) ≥ L i + R i for 2 ≤ i ≤ n - 2
  have hgrow : ∀ i, 2 ≤ i → i ≤ n - 2 → L i + R i ≤ L (i + 1) + R (i + 1) := by
    intro i hi1 hi2
    rw [hrec (i + 1) (by omega) (by omega)]
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hi_mem : i ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hne : (1 : ℕ) ≠ i := by omega
    have hpair : ({1, i} : Finset ℕ) ⊆ Finset.Icc 1 i := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair (f := fun j => L j * R (i + 1 - j))
      (fun j _ _ => mul_nonneg (hL_nn j) (hR_nn _))
    rw [Finset.sum_pair hne] at hle
    have hsub1 : i + 1 - 1 = i := by omega
    have hsub2 : i + 1 - i = 1 := by omega
    rw [hsub1, hsub2, hL1, hR1, one_mul, mul_one] at hle
    simp only [Nat.add_sub_cancel]
    linarith
  -- Apply Lemma 10 to v_i = (L i * ρ^i, R i * ρ^i) for each i ∈ Icc 2 (n - 2)
  have hstep : ∀ i ∈ Finset.Icc 2 (n - 2),
      ρ * (L i * R (n - i) + R i * L (n - i)) * ρ ^ n ≤
      (L (i + 1) * R (n - i) + R (i + 1) * L (n - i)) * ρ ^ (n + 1) +
      (L i * R (n - i + 1) + R i * L (n - i + 1)) * ρ ^ (n + 1) +
      2 * (L (i + 1) * R (n - i + 1) + R (i + 1) * L (n - i + 1)) * ρ ^ (n + 2) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hgi := hgrow i hi.1 hi.2
    have hgj := hgrow (n - i) (by omega) (by omega)
    have hv : ρ * (L i * ρ ^ i + R i * ρ ^ i) ≤ L (i + 1) * ρ ^ (i + 1) + R (i + 1) * ρ ^ (i + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hgi (mul_nonneg hρ_pos.le (pow_nonneg hρ_pos.le i))
      rw [pow_succ]; linarith
    have hw : ρ * (L (n - i) * ρ ^ (n - i) + R (n - i) * ρ ^ (n - i)) ≤
        L (n - i + 1) * ρ ^ (n - i + 1) + R (n - i + 1) * ρ ^ (n - i + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hgj (mul_nonneg hρ_pos.le (pow_nonneg hρ_pos.le (n - i)))
      rw [pow_succ]; linarith
    have h10 := lemma10 hρ
      (mul_nonneg (hL_nn i) (pow_nonneg hρ_pos.le i))
      (mul_nonneg (hR_nn i) (pow_nonneg hρ_pos.le i))
      (mul_nonneg (hL_nn (i + 1)) (pow_nonneg hρ_pos.le (i + 1)))
      (mul_nonneg (hR_nn (i + 1)) (pow_nonneg hρ_pos.le (i + 1)))
      (mul_nonneg (hL_nn (n - i)) (pow_nonneg hρ_pos.le (n - i)))
      (mul_nonneg (hR_nn (n - i)) (pow_nonneg hρ_pos.le (n - i)))
      (mul_nonneg (hL_nn (n - i + 1)) (pow_nonneg hρ_pos.le (n - i + 1)))
      (mul_nonneg (hR_nn (n - i + 1)) (pow_nonneg hρ_pos.le (n - i + 1)))
      hv hw
    have hp0 : ρ ^ i * ρ ^ (n - i) = ρ ^ n := by rw [← pow_add]; congr 1; omega
    have hp1 : ρ ^ (i + 1) * ρ ^ (n - i) = ρ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
    have hp2 : ρ ^ i * ρ ^ (n - i + 1) = ρ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
    have hp3 : ρ ^ (i + 1) * ρ ^ (n - i + 1) = ρ ^ (n + 2) := by rw [← pow_add]; congr 1; omega
    calc ρ * (L i * R (n - i) + R i * L (n - i)) * ρ ^ n
        = ρ * (L i * ρ ^ i * (R (n - i) * ρ ^ (n - i)) + R i * ρ ^ i * (L (n - i) * ρ ^ (n - i))) := by
          rw [← hp0]; ring
      _ ≤ _ := h10
      _ = (L (i + 1) * R (n - i) + R (i + 1) * L (n - i)) * (ρ ^ (i + 1) * ρ ^ (n - i)) +
          (L i * R (n - i + 1) + R i * L (n - i + 1)) * (ρ ^ i * ρ ^ (n - i + 1)) +
          2 * (L (i + 1) * R (n - i + 1) + R (i + 1) * L (n - i + 1)) * (ρ ^ (i + 1) * ρ ^ (n - i + 1)) := by ring
      _ = (L (i + 1) * R (n - i) + R (i + 1) * L (n - i)) * ρ ^ (n + 1) +
          (L i * R (n - i + 1) + R i * L (n - i + 1)) * ρ ^ (n + 1) +
          2 * (L (i + 1) * R (n - i + 1) + R (i + 1) * L (n - i + 1)) * ρ ^ (n + 2) := by
          rw [hp1, hp2, hp3]
  -- Sum hstep over i ∈ Icc 2 (n - 2)
  have hsum_step := Finset.sum_le_sum hstep
  -- LHS sum = 2 * ρ * (totalM n L R * ρ^n - b)
  have hlhs :
      (∑ i ∈ Finset.Icc 2 (n - 2), ρ * (L i * R (n - i) + R i * L (n - i)) * ρ ^ n) =
      2 * ρ * (totalM n L R * ρ ^ n - b) := by
    have hmid_eq : ∑ i ∈ Finset.Icc 2 (n - 2), L i * R (n - i) =
        totalM n L R - (L (n - 1) + R (n - 1)) := by
      unfold totalM
      have hset : Finset.Icc 1 (n - 1) = insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot1 : (1 : ℕ) ∉ insert (n - 1) (Finset.Icc 2 (n - 2)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : n - 1 ∉ Finset.Icc 2 (n - 2) := by simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
      have hsub1 : n - (n - 1) = 1 := by omega
      rw [hsub1, hL1, hR1, one_mul, mul_one]; ring
    have hmid_sw : ∑ i ∈ Finset.Icc 2 (n - 2), R i * L (n - i) =
        ∑ i ∈ Finset.Icc 2 (n - 2), L i * R (n - i) := by
      refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 heq; rw [Finset.mem_Icc] at hi1 hi2; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; rw [Finset.mem_Icc] at hi
        have hsub : n - (n - i) = i := by omega
        rw [hsub, mul_comm]
    have hdist : ∑ i ∈ Finset.Icc 2 (n - 2), ρ * (L i * R (n - i) + R i * L (n - i)) * ρ ^ n =
        ρ * ρ ^ n * ((∑ i ∈ Finset.Icc 2 (n - 2), L i * R (n - i)) +
                     (∑ i ∈ Finset.Icc 2 (n - 2), R i * L (n - i))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdist, hmid_sw, hmid_eq]
    dsimp [b]; ring
  -- Define degree-k slices T_{n+1} and T_{n+2} of tailT
  let Tk : ℕ → ℝ := fun k =>
    ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1),
      if i + j = k then L i * R j * ρ ^ k else 0
  have hTk_le : Tk (n + 1) + Tk (n + 2) ≤ tailT n L R ρ := by
    dsimp [Tk]; unfold tailT
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : i + j = n + 1
    · rw [h1]; simp
    · by_cases h2 : i + j = n + 2
      · rw [h2]; simp
      · simp only [h1, h2, ↓reduceIte, add_zero]
        split_ifs
        · exact mul_nonneg (mul_nonneg (hL_nn i) (hR_nn j)) (pow_nonneg hρ_pos.le _)
        · exact le_rfl
  -- Bound each of the 6 single sums in RHS by Tk (n + 1) or Tk (n + 2)
  have hslice_le : ∀ (k : ℕ) (f g : ℕ → ℕ),
      (∀ i ∈ Finset.Icc 2 (n - 2), f i ∈ Finset.Icc 1 (n - 1) ∧ g i ∈ Finset.Icc 1 (n - 1) ∧ f i + g i = k) →
      (∀ i1 ∈ Finset.Icc 2 (n - 2), ∀ i2 ∈ Finset.Icc 2 (n - 2), f i1 = f i2 → i1 = i2) →
      (∑ i ∈ Finset.Icc 2 (n - 2), L (f i) * R (g i) * ρ ^ k) ≤ Tk k := by
    intro k f g hfg hinj
    dsimp [Tk]
    have hinner : ∀ a ∈ Finset.Icc 1 (n - 1),
        (∑ j ∈ Finset.Icc 1 (n - 1), if a + j = k then L a * R j * ρ ^ k else 0) =
        if a < k ∧ k - a ≤ n - 1 then L a * R (k - a) * ρ ^ k else 0 := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      by_cases hcond : a < k ∧ k - a ≤ n - 1
      · simp only [hcond, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (k - a)]
        · have : a + (k - a) = k := by omega
          simp [this]
        · intro j _ hne; simp [show a + j ≠ k by omega]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have : a + j ≠ k := by omega
        simp [this]
    rw [Finset.sum_congr rfl hinner]
    have himg : (∑ i ∈ Finset.Icc 2 (n - 2), L (f i) * R (g i) * ρ ^ k) =
        ∑ a ∈ (Finset.Icc 2 (n - 2)).image f,
          if a < k ∧ k - a ≤ n - 1 then L a * R (k - a) * ρ ^ k else 0 := by
      rw [Finset.sum_image (fun x hx y hy hxy => hinj x hx y hy hxy)]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hf, hg, hsum⟩ := hfg i hi
      rw [Finset.mem_Icc] at hf hg
      have hcond : f i < k ∧ k - f i ≤ n - 1 := by omega
      have hgi : k - f i = g i := by omega
      split_ifs
      rw [hgi]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
      exact (hfg i hi).1
    · intro a _ _
      split_ifs
      · exact mul_nonneg (mul_nonneg (hL_nn a) (hR_nn _)) (pow_nonneg hρ_pos.le k)
      · exact le_rfl
  have hb1 := hslice_le (n + 1) (fun i => i + 1) (fun i => n - i)
    (fun i hi => by rw [Finset.mem_Icc] at hi; exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i1 _ i2 _ h => by omega)
  have hb2 := hslice_le (n + 1) (fun i => n - i) (fun i => i + 1)
    (fun i hi => by rw [Finset.mem_Icc] at hi; exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i1 hi1 i2 hi2 h => by rw [Finset.mem_Icc] at hi1 hi2; omega)
  have hb3 := hslice_le (n + 1) (fun i => i) (fun i => n - i + 1)
    (fun i hi => by rw [Finset.mem_Icc] at hi; exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i1 _ i2 _ h => h)
  have hb4 := hslice_le (n + 1) (fun i => n - i + 1) (fun i => i)
    (fun i hi => by rw [Finset.mem_Icc] at hi; exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i1 hi1 i2 hi2 h => by rw [Finset.mem_Icc] at hi1 hi2; omega)
  have hb5 := hslice_le (n + 2) (fun i => i + 1) (fun i => n - i + 1)
    (fun i hi => by rw [Finset.mem_Icc] at hi; exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i1 _ i2 _ h => by omega)
  have hb6 := hslice_le (n + 2) (fun i => n - i + 1) (fun i => i + 1)
    (fun i hi => by rw [Finset.mem_Icc] at hi; exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i1 hi1 i2 hi2 h => by rw [Finset.mem_Icc] at hi1 hi2; omega)
  have hrhs :
      (∑ i ∈ Finset.Icc 2 (n - 2),
        ((L (i + 1) * R (n - i) + R (i + 1) * L (n - i)) * ρ ^ (n + 1) +
         (L i * R (n - i + 1) + R i * L (n - i + 1)) * ρ ^ (n + 1) +
         2 * (L (i + 1) * R (n - i + 1) + R (i + 1) * L (n - i + 1)) * ρ ^ (n + 2))) ≤
      4 * (Tk (n + 1) + Tk (n + 2)) := by
    have hsplit_rhs :
        (∑ i ∈ Finset.Icc 2 (n - 2),
          ((L (i + 1) * R (n - i) + R (i + 1) * L (n - i)) * ρ ^ (n + 1) +
           (L i * R (n - i + 1) + R i * L (n - i + 1)) * ρ ^ (n + 1) +
           2 * (L (i + 1) * R (n - i + 1) + R (i + 1) * L (n - i + 1)) * ρ ^ (n + 2))) =
        (∑ i ∈ Finset.Icc 2 (n - 2), L (i + 1) * R (n - i) * ρ ^ (n + 1)) +
        (∑ i ∈ Finset.Icc 2 (n - 2), L (n - i) * R (i + 1) * ρ ^ (n + 1)) +
        (∑ i ∈ Finset.Icc 2 (n - 2), L i * R (n - i + 1) * ρ ^ (n + 1)) +
        (∑ i ∈ Finset.Icc 2 (n - 2), L (n - i + 1) * R i * ρ ^ (n + 1)) +
        2 * (∑ i ∈ Finset.Icc 2 (n - 2), L (i + 1) * R (n - i + 1) * ρ ^ (n + 2)) +
        2 * (∑ i ∈ Finset.Icc 2 (n - 2), L (n - i + 1) * R (i + 1) * ρ ^ (n + 2)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit_rhs]
    linarith
  linarith

/-! ## Part 6: Combined quadratic bound and one-shot rational certification -/

/-- **Combined Blackburn (2026) Quadratic Bound** (eliminating `b` from Lemmas 9 & 11):
`4(2 - ρ) u - u^2 ≤ 4(ρ^2 - 2ρ + 2)(2ρ - 1)` for `u = m * ρ^n`. -/
private theorem blackburn_quadratic {n : ℕ} (hn : 4 ≤ n) {L R : ℕ → ℝ}
    (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i = ∑ j ∈ Finset.Icc 1 (i - 1), L j * R (i - j))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1) (hρ_gt : (1 : ℝ) / 2 < ρ)
    (hLρ : polyP n L ρ = 1) (hnorm : L (n - 1) = 0 ∨ polyP n R ρ = 1) :
    let u := totalM n L R * ρ ^ n
    4 * (2 - ρ) * u - u ^ 2 ≤ 4 * (ρ ^ 2 - 2 * ρ + 2) * (2 * ρ - 1) := by
  intro u
  set b := ρ ^ n * (L (n - 1) + R (n - 1))
  have hb_nn : 0 ≤ b := mul_nonneg (pow_nonneg hρ_pos.le n) (add_nonneg (hL_nn _) (hR_nn _))
  have hb_le_u : b ≤ u := by
    have hle : L (n - 1) + R (n - 1) ≤ totalM n L R := by
      unfold totalM
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hn1_mem : n - 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hne : (1 : ℕ) ≠ n - 1 := by omega
      have hpair : ({1, n - 1} : Finset ℕ) ⊆ Finset.Icc 1 (n - 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair
        (f := fun j => L j * R (n - j)) (fun j _ _ => mul_nonneg (hL_nn j) (hR_nn _))
      rw [Finset.sum_pair hne] at hsum
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub, hL1, hR1, one_mul, mul_one] at hsum
      linarith
    dsimp [b, u]
    nlinarith [pow_nonneg hρ_pos.le n]
  have hL9 := lemma9 hn hL_nn hR_nn hL1 hR1 hρ_pos hLρ hnorm
  have hL11 := lemma11 hn hL_nn hR_nn hL1 hR1 hrec hρ_gt.le
  have hid : u + tailT n L R ρ = 2 * ρ - 1 := by
    have h := poly_identity (by omega) hL1 hR1 hrec ρ
    rw [hLρ] at h; dsimp [u]; linarith
  -- Eliminate b: multiply Lemma 9 by (ρ / 2) ≥ 0 and Lemma 11 by ((1 - ρ) / ρ) ≥ 0
  have h9_mul : (ρ / 2) * (((1 - ρ) / ρ) * b - b ^ 2 / (4 * ρ ^ 2)) ≤ (ρ / 2) * tailT n L R ρ :=
    mul_le_mul_of_nonneg_left hL9 (by linarith)
  have h11_mul : ((1 - ρ) / ρ) * ((ρ / 2) * (u - b)) ≤ ((1 - ρ) / ρ) * tailT n L R ρ :=
    mul_le_mul_of_nonneg_left hL11 (div_nonneg (by linarith) hρ_pos.le)
  have hcomb : (ρ / 2) * (((1 - ρ) / ρ) * b - b ^ 2 / (4 * ρ ^ 2)) +
      ((1 - ρ) / ρ) * ((ρ / 2) * (u - b)) ≤
      (ρ / 2 + (1 - ρ) / ρ) * tailT n L R ρ := by linarith
  -- Since 0 ≤ b ≤ u, b^2 ≤ u^2
  have hb2 : b ^ 2 ≤ u ^ 2 := by nlinarith
  have hT_eq : tailT n L R ρ = 2 * ρ - 1 - u := by linarith
  rw [hT_eq] at hcomb
  -- Multiply by 8 * ρ > 0 to clear all denominators
  have h8ρ : 0 < 8 * ρ := by linarith
  have hcleared :
      (8 * ρ) * ((ρ / 2) * (((1 - ρ) / ρ) * b - b ^ 2 / (4 * ρ ^ 2)) +
        ((1 - ρ) / ρ) * ((ρ / 2) * (u - b))) ≤
      (8 * ρ) * ((ρ / 2 + (1 - ρ) / ρ) * (2 * ρ - 1 - u)) :=
    mul_le_mul_of_nonneg_left hcomb h8ρ.le
  have hlhs_simp :
      (8 * ρ) * ((ρ / 2) * (((1 - ρ) / ρ) * b - b ^ 2 / (4 * ρ ^ 2)) +
        ((1 - ρ) / ρ) * ((ρ / 2) * (u - b))) =
      4 * ρ * (1 - ρ) * u - b ^ 2 := by
    field_simp [hρ_pos.ne']; ring
  have hrhs_simp :
      (8 * ρ) * ((ρ / 2 + (1 - ρ) / ρ) * (2 * ρ - 1 - u)) =
      4 * (ρ ^ 2 - 2 * ρ + 2) * (2 * ρ - 1 - u) := by
    field_simp [hρ_pos.ne']; ring
  rw [hlhs_simp, hrhs_simp] at hcleared
  linarith

/-- Bernoulli bound: for `n ≥ 2` and `1/2 < ρ ≤ ρ_max := n / (2(n - 1))`,
`(2ρ - 1) / ρ^n ≤ (2ρ_max - 1) / ρ_max^n`. -/
private theorem bernoulli_ratio_le {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ_gt : (1 : ℝ) / 2 < ρ) (_hρ_le : ρ ≤ (n : ℝ) / (2 * ((n : ℝ) - 1))) :
    let ρm : ℝ := (n : ℝ) / (2 * ((n : ℝ) - 1))
    (2 * ρ - 1) / ρ ^ n ≤ (2 * ρm - 1) / ρm ^ n := by
  intro ρm
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hρ_pos : 0 < ρ := by linarith
  have hρm_pos : 0 < ρm := div_pos (by linarith) (by linarith)
  -- Let δ = 1 - ρ / ρm ∈ [0, 1). By Bernoulli: (1 - δ)^n ≥ 1 - n * δ
  let δ : ℝ := 1 - ρ / ρm
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]; have : 0 < ρ / ρm := div_pos hρ_pos hρm_pos; linarith
  have hbern : 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
    have h1δ : 0 ≤ 1 - δ := by linarith
    have hgen : ∀ k : ℕ, 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        have hmul := mul_le_mul_of_nonneg_right ih h1δ
        rw [pow_succ]
        nlinarith [sq_nonneg δ]
    exact hgen n
  have h1sub : 1 - δ = ρ / ρm := by dsimp [δ]; ring
  rw [h1sub, div_pow] at hbern
  have hlin : 1 - (n : ℝ) * δ = (2 * ρ - 1) / (2 * ρm - 1) := by
    dsimp [δ, ρm]
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  rw [hlin] at hbern
  have h2ρm_pos : 0 < 2 * ρm - 1 := by
    dsimp [ρm]
    rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * ((n : ℝ) - 1))]
    linarith
  rw [div_le_div_iff₀ (pow_pos hρ_pos n) (pow_pos hρm_pos n)]
  rw [div_le_div_iff₀ h2ρm_pos (pow_pos hρm_pos n)] at hbern
  linarith

/-- **One-Shot Blackburn Certification Bridge**:
For any `n ≥ 4` and target integer `B`, let `ρm = n / (2(n - 1))` and
`w0 = (B + 1) * ρm^n / (2 * ρm - 1)`. If `5 / 6 ≤ w0` and
`4(2 - ρm) w0 - (2ρm - 1) w0^2 - 4(ρm^2 - 2ρm + 2) > 0`, then `UpperBound n B`. -/
private theorem upperBound_of_blackburn (n B : ℕ) (hn : 4 ≤ n)
    (hw0_lo : (5 : ℝ) / 6 ≤ ((B + 1 : ℕ) : ℝ) * ((n : ℝ) / (2 * ((n : ℝ) - 1))) ^ n /
      (2 * ((n : ℝ) / (2 * ((n : ℝ) - 1))) - 1))
    (hg_pos :
      let ρm : ℝ := (n : ℝ) / (2 * ((n : ℝ) - 1))
      let w0 : ℝ := ((B + 1 : ℕ) : ℝ) * ρm ^ n / (2 * ρm - 1)
      0 < 4 * (2 - ρm) * w0 - (2 * ρm - 1) * w0 ^ 2 - 4 * (ρm ^ 2 - 2 * ρm + 2)) :
    UpperBound n B := by
  intro C hC
  by_contra hgt
  push Not at hgt
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l, r, hl1, hr1, hrec, hcard⟩ := exists_lr_decomposition (by omega) hC hne
  let L0 : ℕ → ℝ := fun i => (l i : ℝ)
  let R0 : ℕ → ℝ := fun i => (r i : ℝ)
  have hL0_nn : ∀ i, 0 ≤ L0 i := fun i => Nat.cast_nonneg _
  have hR0_nn : ∀ i, 0 ≤ R0 i := fun i => Nat.cast_nonneg _
  have hL01 : L0 1 = 1 := by simp [L0, hl1]
  have hR01 : R0 1 = 1 := by simp [R0, hr1]
  have hrec0 : ∀ i, 2 ≤ i → i ≤ n - 1 → L0 i + R0 i = ∑ j ∈ Finset.Icc 1 (i - 1), L0 j * R0 (i - j) := by
    intro i hi1 hi2
    have := hrec i hi1 hi2
    dsimp only [L0, R0]
    exact_mod_cast this
  obtain ⟨L, R, ρ, hL_nn, hR_nn, hL1, hR1, hrec', hMeq, hρ_pos, hρ_le1, hLρ, hRρ, hnorm⟩ :=
    exists_normalized_root hn hL0_nn hR0_nn hL01 hR01 hrec0
  have hm_ge : ((B + 1 : ℕ) : ℝ) ≤ totalM n L R := by
    rw [hMeq]
    have hnat : B + 1 ≤ ∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j) := by omega
    have hcast : ((B + 1 : ℕ) : ℝ) ≤ ((∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [totalM, L0, R0] using hcast
  have hm_pos : 0 < totalM n L R := by
    have : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    linarith
  obtain ⟨hρ_gt, hρ_le⟩ := lemma8 hn hL_nn hR_nn hL1 hR1 hrec' hρ_pos hLρ hRρ hm_pos
  have hquad := blackburn_quadratic hn hL_nn hR_nn hL1 hR1 hrec' hρ_pos hρ_le1 hρ_gt hLρ hnorm
  set ρm : ℝ := (n : ℝ) / (2 * ((n : ℝ) - 1))
  set w0 : ℝ := ((B + 1 : ℕ) : ℝ) * ρm ^ n / (2 * ρm - 1)
  have h2ρ_pos : 0 < 2 * ρ - 1 := by linarith
  set w : ℝ := totalM n L R * ρ ^ n / (2 * ρ - 1)
  have hw_le1 : w ≤ 1 := by
    have hid := poly_identity (by omega) hL1 hR1 hrec' ρ
    rw [hLρ] at hid
    have hT_nn := tailT_nonneg n hL_nn hR_nn hρ_pos.le
    have hu_le : totalM n L R * ρ ^ n ≤ 2 * ρ - 1 := by linarith
    exact (div_le_one h2ρ_pos).mpr hu_le
  -- Bernoulli gives w ≥ w0
  have hw_ge_w0 : w0 ≤ w := by
    have hbern := bernoulli_ratio_le hn hρ_gt hρ_le
    have h2ρm_pos : 0 < 2 * ρm - 1 := by
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp [ρm]; rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * ((n : ℝ) - 1))]; linarith
    have hρm_pos : 0 < ρm := by
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_pos (by linarith) (by linarith)
    have hinv : ρm ^ n / (2 * ρm - 1) ≤ ρ ^ n / (2 * ρ - 1) := by
      rw [div_le_div_iff₀ h2ρm_pos h2ρ_pos]
      rw [div_le_div_iff₀ (pow_pos hρ_pos n) (pow_pos hρm_pos n)] at hbern
      linarith
    have h1 : ((B + 1 : ℕ) : ℝ) * (ρm ^ n / (2 * ρm - 1)) ≤
        totalM n L R * (ρ ^ n / (2 * ρ - 1)) :=
      mul_le_mul hm_ge hinv (div_nonneg (pow_nonneg hρm_pos.le n) h2ρm_pos.le) hm_pos.le
    dsimp [w0, w]
    linarith [mul_div_assoc ((B + 1 : ℕ) : ℝ) (ρm ^ n) (2 * ρm - 1),
              mul_div_assoc (totalM n L R) (ρ ^ n) (2 * ρ - 1)]
  -- Divide hquad by (2ρ - 1) > 0: g(ρ, w) ≤ 0
  have hg_ρw : 4 * (2 - ρ) * w - (2 * ρ - 1) * w ^ 2 - 4 * (ρ ^ 2 - 2 * ρ + 2) ≤ 0 := by
    have hu_eq : totalM n L R * ρ ^ n = w * (2 * ρ - 1) := by
      dsimp [w]; rw [div_mul_cancel₀ _ h2ρ_pos.ne']
    dsimp only at hquad
    rw [hu_eq] at hquad
    have hfac : (4 * (2 - ρ) * w - (2 * ρ - 1) * w ^ 2 - 4 * (ρ ^ 2 - 2 * ρ + 2)) * (2 * ρ - 1) ≤ 0 := by
      nlinarith
    exact nonpos_of_mul_nonpos_left hfac h2ρ_pos
  -- Step A: g(ρm, w0) ≤ g(ρm, w)
  have hρm_le23 : ρm ≤ 2 / 3 := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [ρm]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hstepA :
      4 * (2 - ρm) * w0 - (2 * ρm - 1) * w0 ^ 2 - 4 * (ρm ^ 2 - 2 * ρm + 2) ≤
      4 * (2 - ρm) * w - (2 * ρm - 1) * w ^ 2 - 4 * (ρm ^ 2 - 2 * ρm + 2) := by
    have hdiff :
        (4 * (2 - ρm) * w - (2 * ρm - 1) * w ^ 2 - 4 * (ρm ^ 2 - 2 * ρm + 2)) -
        (4 * (2 - ρm) * w0 - (2 * ρm - 1) * w0 ^ 2 - 4 * (ρm ^ 2 - 2 * ρm + 2)) =
        (w - w0) * (4 * (2 - ρm) - (2 * ρm - 1) * (w + w0)) := by ring
    have hw_lo : (5 : ℝ) / 6 ≤ w := le_trans hw0_lo hw_ge_w0
    have hw0_le1 : w0 ≤ 1 := le_trans hw_ge_w0 hw_le1
    have hfac_pos : 0 ≤ 4 * (2 - ρm) - (2 * ρm - 1) * (w + w0) := by
      have : (2 * ρm - 1) * (w + w0) ≤ (2 * ρm - 1) * 2 := by nlinarith
      linarith
    have : 0 ≤ (w - w0) * (4 * (2 - ρm) - (2 * ρm - 1) * (w + w0)) :=
      mul_nonneg (by linarith) hfac_pos
    linarith
  -- Step B: g(ρm, w) ≤ g(ρ, w)
  have hstepB :
      4 * (2 - ρm) * w - (2 * ρm - 1) * w ^ 2 - 4 * (ρm ^ 2 - 2 * ρm + 2) ≤
      4 * (2 - ρ) * w - (2 * ρ - 1) * w ^ 2 - 4 * (ρ ^ 2 - 2 * ρ + 2) := by
    have hdiff :
        (4 * (2 - ρm) * w - (2 * ρm - 1) * w ^ 2 - 4 * (ρm ^ 2 - 2 * ρm + 2)) -
        (4 * (2 - ρ) * w - (2 * ρ - 1) * w ^ 2 - 4 * (ρ ^ 2 - 2 * ρ + 2)) =
        (ρm - ρ) * (8 - 4 * (ρm + ρ) - 4 * w - 2 * w ^ 2) := by ring
    have hw_lo : (5 : ℝ) / 6 ≤ w := le_trans hw0_lo hw_ge_w0
    have hfac_neg : 8 - 4 * (ρm + ρ) - 4 * w - 2 * w ^ 2 ≤ 0 := by nlinarith
    have : (ρm - ρ) * (8 - 4 * (ρm + ρ) - 4 * w - 2 * w ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hfac_neg
    linarith
  -- Contradiction: 0 < g(ρm, w0) ≤ g(ρm, w) ≤ g(ρ, w) ≤ 0
  linarith

/-! ## Part 7: Certified Blackburn (2026) upper bounds for `n = 18..35` -/

public theorem upperBound_18 : UpperBound 18 4616 :=
  upperBound_of_blackburn 18 4616 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_19 : UpperBound 19 8730 :=
  upperBound_of_blackburn 19 8730 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_20 : UpperBound 20 16561 :=
  upperBound_of_blackburn 20 16561 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_21 : UpperBound 21 31497 :=
  upperBound_of_blackburn 21 31497 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_22 : UpperBound 22 60051 :=
  upperBound_of_blackburn 22 60051 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_23 : UpperBound 23 114740 :=
  upperBound_of_blackburn 23 114740 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_24 : UpperBound 24 219672 :=
  upperBound_of_blackburn 24 219672 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_25 : UpperBound 25 421338 :=
  upperBound_of_blackburn 25 421338 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_26 : UpperBound 26 809502 :=
  upperBound_of_blackburn 26 809502 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_27 : UpperBound 27 1557682 :=
  upperBound_of_blackburn 27 1557682 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_28 : UpperBound 28 3001676 :=
  upperBound_of_blackburn 28 3001676 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_29 : UpperBound 29 5791995 :=
  upperBound_of_blackburn 29 5791995 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_30 : UpperBound 30 11190039 :=
  upperBound_of_blackburn 30 11190039 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_31 : UpperBound 31 21644022 :=
  upperBound_of_blackburn 31 21644022 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_32 : UpperBound 32 41909716 :=
  upperBound_of_blackburn 32 41909716 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_33 : UpperBound 33 81232962 :=
  upperBound_of_blackburn 33 81232962 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_34 : UpperBound 34 157602775 :=
  upperBound_of_blackburn 34 157602775 (by omega) (by norm_num) (by norm_num)

public theorem upperBound_35 : UpperBound 35 306044776 :=
  upperBound_of_blackburn 35 306044776 (by omega) (by norm_num) (by norm_num)

end LeapsInBounds.Proofs.NonOverlappingBlackburn
