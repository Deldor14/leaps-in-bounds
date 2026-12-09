module

public import LeapsInBounds.Statements.Zarankiewicz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
  # Upper Bounds for Zarankiewicz Numbers via DGH and Recursive Neighborhood-Load LPs (`ZarankiewiczUpperDGH`)

  Pure-kernel Lean 4 formalizations of upper bounds on diagonal Zarankiewicz
  numbers `z(n; t) = Z(n, n, t, t)`:

  1. **Davies–Gill–Horsley (2026, Theorem 1.2) degree-weighted inequality** (`dgh_ineq`)
     combined with exact integer Farkas LP certificates (`checkLPCert`) and iterated row deletion.
  2. **Recursive asymmetric `K_{s,t}`-free neighborhood-load Farkas LP**
     (`sum_colDeg_mul_pred_le`, `upperBoundAsym_neighSq`, `upperBoundAsym_neighRect`)
     verified over a compressed DAG combining Roman bounds, DGH bounds on `(2, 2)`,
     transpose symmetry, and iterated row/column deletion.

  All proofs run purely inside the Lean 4 kernel (no `native_decide`, no `sorryAx`)
  and depend only on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace LeapsInBounds.Proofs.ZarankiewiczUpperDGH

open LeapsInBounds.Zarankiewicz

/-! ## Rectangular Matrix Definitions and Incidence Sums -/

private def HasAllOnesRect {m n : ℕ} (t : ℕ) (M : Fin m → Fin n → Bool) : Prop :=
  ∃ rows : Finset (Fin m), ∃ cols : Finset (Fin n),
    rows.card = t ∧ cols.card = t ∧ ∀ r ∈ rows, ∀ c ∈ cols, M r c = true

private def onesRect {m n : ℕ} (M : Fin m → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n => M p.1 p.2 = true).card

private def UpperBoundRect (m n t k : ℕ) : Prop :=
  ∀ M : Fin m → Fin n → Bool, ¬ HasAllOnesRect t M → onesRect M ≤ k

private theorem upperBound_of_rect {n t k : ℕ} (h : UpperBoundRect n n t k) :
    UpperBound n t k := by
  intro M hfree
  exact h M hfree

private def colDeg {m n : ℕ} (M : Fin m → Fin n → Bool) (c : Fin n) : ℕ :=
  (Finset.univ.filter fun r : Fin m => M r c = true).card

private def rowDeg {m n : ℕ} (M : Fin m → Fin n → Bool) (r : Fin m) : ℕ :=
  (Finset.univ.filter fun c : Fin n => M r c = true).card

private def rowZeros {m n : ℕ} (M : Fin m → Fin n → Bool) (r : Fin m) : ℕ :=
  (Finset.univ.filter fun c : Fin n => M r c = false).card

private theorem sum_colDeg_eq_onesRect {m n : ℕ} (M : Fin m → Fin n → Bool) :
    ∑ c : Fin n, colDeg M c = onesRect M := by
  unfold colDeg onesRect
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem sum_rowDeg_eq_onesRect {m n : ℕ} (M : Fin m → Fin n → Bool) :
    ∑ r : Fin m, rowDeg M r = onesRect M := by
  unfold rowDeg onesRect
  simp only [Finset.card_filter, Fintype.sum_prod_type]


/-! ## Roman (1975) Convexity Inequality and Rectangular Upper Bound -/

private theorem mul_choose_succ : ∀ k u : ℕ,
    (u + 1) * Nat.choose (k + 1) (u + 1) = (k + 1) * Nat.choose k u
  | 0, 0 => by simp
  | 0, u + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero,
      Nat.mul_zero]
  | k + 1, 0 => by simp [Nat.choose_one_right]
  | k + 1, u + 1 => by
    have ih1 := mul_choose_succ k (u + 1)
    have ih2 := mul_choose_succ k u
    have hpas : Nat.choose (k + 1) (u + 1) = Nat.choose k u + Nat.choose k (u + 1) := by
      have h := Nat.choose_succ_succ k u
      simp only [Nat.succ_eq_add_one] at h
      omega
    calc (u + 1 + 1) * Nat.choose (k + 1 + 1) (u + 1 + 1)
        = (u + 1 + 1) * (Nat.choose (k + 1) (u + 1) + Nat.choose (k + 1) (u + 1 + 1)) := by
            rw [Nat.choose_succ_succ]
      _ = (u + 1) * Nat.choose (k + 1) (u + 1) + Nat.choose (k + 1) (u + 1) +
            (u + 1 + 1) * Nat.choose (k + 1) (u + 1 + 1) := by
            rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      _ = (k + 1) * Nat.choose k u + Nat.choose (k + 1) (u + 1) +
            (k + 1) * Nat.choose k (u + 1) := by rw [ih2, ih1]
      _ = (k + 1) * (Nat.choose k u + Nat.choose k (u + 1)) + Nat.choose (k + 1) (u + 1) := by
            rw [Nat.mul_add]; ac_rfl
      _ = (k + 1) * Nat.choose (k + 1) (u + 1) + Nat.choose (k + 1) (u + 1) := by
            rw [← hpas]
      _ = (k + 1 + 1) * Nat.choose (k + 1) (u + 1) := by
            rw [Nat.add_mul (k + 1) 1, Nat.one_mul]

private theorem roman_tangent_eq (k t : ℕ) (ht : 1 ≤ t) :
    Nat.choose k (t - 1) * (k + 1) =
      Nat.choose (k + 1) t + (t - 1) * Nat.choose (k + 1) t := by
  cases t with
  | zero => omega
  | succ u =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_comm (Nat.choose k u) (k + 1), ← mul_choose_succ k u]
    rw [Nat.add_comm u 1, Nat.add_mul, Nat.one_mul]

private theorem roman_convexity_down (k t : ℕ) (ht : 1 ≤ t) :
    ∀ j ≤ k + 1,
      Nat.choose k (t - 1) * (k + 1 - j) ≤
        Nat.choose (k + 1 - j) t + (t - 1) * Nat.choose (k + 1) t
  | 0, _ => by simp [roman_tangent_eq k t ht]
  | j + 1, hj => by
    have ih := roman_convexity_down k t ht j (by omega)
    rw [show k + 1 - (j + 1) = k - j by omega]
    rw [show k + 1 - j = (k - j) + 1 by omega] at ih
    cases t with
    | zero => omega
    | succ u =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.mul_add, Nat.mul_one] at ih
      have hpas : Nat.choose ((k - j) + 1) (u + 1) =
          Nat.choose (k - j) u + Nat.choose (k - j) (u + 1) := by
        have h := Nat.choose_succ_succ (k - j) u
        simp only [Nat.succ_eq_add_one] at h
        omega
      rw [hpas] at ih
      have hle : Nat.choose (k - j) u ≤ Nat.choose k u :=
        Nat.choose_le_choose u (by omega)
      omega

private theorem roman_convexity_up (k t : ℕ) (ht : 1 ≤ t) :
    ∀ j : ℕ,
      Nat.choose k (t - 1) * (k + 1 + j) ≤
        Nat.choose (k + 1 + j) t + (t - 1) * Nat.choose (k + 1) t
  | 0 => by simp [roman_tangent_eq k t ht]
  | j + 1 => by
    have ih := roman_convexity_up k t ht j
    cases t with
    | zero => omega
    | succ u =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega]
      have hpas : Nat.choose ((k + 1 + j) + 1) (u + 1) =
          Nat.choose (k + 1 + j) u + Nat.choose (k + 1 + j) (u + 1) := by
        have h := Nat.choose_succ_succ (k + 1 + j) u
        simp only [Nat.succ_eq_add_one] at h
        omega
      rw [Nat.mul_add, Nat.mul_one, hpas]
      have hle : Nat.choose k u ≤ Nat.choose (k + 1 + j) u :=
        Nat.choose_le_choose u (by omega)
      omega

private theorem roman_convexity (k t d : ℕ) (ht : 1 ≤ t) :
    Nat.choose k (t - 1) * d ≤ Nat.choose d t + (t - 1) * Nat.choose (k + 1) t := by
  by_cases hd : d ≤ k + 1
  · have h := roman_convexity_down k t ht (k + 1 - d) (by omega)
    rwa [show k + 1 - (k + 1 - d) = d by omega] at h
  · have h := roman_convexity_up k t ht (d - (k + 1))
    rwa [show k + 1 + (d - (k + 1)) = d by omega] at h


private theorem sum_choose_colDeg_le {m n t : ℕ} (ht : 1 ≤ t) {M : Fin m → Fin n → Bool}
    (hfree : ¬ HasAllOnesRect t M) :
    ∑ c : Fin n, Nat.choose (colDeg M c) t ≤ (t - 1) * Nat.choose m t := by
  let T : Finset (Finset (Fin m)) := Finset.univ.powersetCard t
  have hcol_le : ∀ rows ∈ T,
      (Finset.univ.filter fun c : Fin n => ∀ r ∈ rows, M r c = true).card ≤ t - 1 := by
    intro rows hrows
    have hrc : rows.card = t := (Finset.mem_powersetCard.mp hrows).2
    by_contra hlt
    have hge : t ≤ (Finset.univ.filter fun c : Fin n => ∀ r ∈ rows, M r c = true).card := by
      omega
    obtain ⟨cols, hsub, hcc⟩ := Finset.exists_subset_card_eq hge
    refine hfree ⟨rows, cols, hrc, hcc, fun r hr c hc => ?_⟩
    exact (Finset.mem_filter.mp (hsub hc)).2 r hr
  have hswap :
      ∑ rows ∈ T, ∑ c : Fin n, (if ∀ r ∈ rows, M r c = true then 1 else 0) =
        ∑ c : Fin n, ∑ rows ∈ T, (if ∀ r ∈ rows, M r c = true then 1 else 0) :=
    Finset.sum_comm
  have hlhs :
      ∑ rows ∈ T, ∑ c : Fin n, (if ∀ r ∈ rows, M r c = true then 1 else 0) ≤
        (t - 1) * Nat.choose m t := by
    calc ∑ rows ∈ T, ∑ c : Fin n, (if ∀ r ∈ rows, M r c = true then 1 else 0)
        = ∑ rows ∈ T, (Finset.univ.filter fun c : Fin n => ∀ r ∈ rows, M r c = true).card := by
            refine Finset.sum_congr rfl fun rows _ => ?_
            rw [Finset.card_filter]
      _ ≤ ∑ _rows ∈ T, (t - 1) := Finset.sum_le_sum fun rows hrows => hcol_le rows hrows
      _ = T.card * (t - 1) := by simp
      _ = (t - 1) * Nat.choose m t := by
            simp only [T, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.mul_comm _ _
  have hrhs :
      ∑ c : Fin n, ∑ rows ∈ T, (if ∀ r ∈ rows, M r c = true then 1 else 0) =
        ∑ c : Fin n, Nat.choose (colDeg M c) t := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.card_filter]
    have hset :
        T.filter (fun rows => ∀ r ∈ rows, M r c = true) =
          (Finset.univ.filter fun r : Fin m => M r c = true).powersetCard t := by
      ext rows
      simp only [T, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hcard⟩, hM⟩ =>
          ⟨fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, hM r hr⟩, hcard⟩,
        fun ⟨hsub, hcard⟩ =>
          ⟨⟨Finset.subset_univ _, hcard⟩, fun r hr => (Finset.mem_filter.mp (hsub hr)).2⟩⟩
    rw [hset, Finset.card_powersetCard]
    rfl
  rw [← hrhs, ← hswap]
  exact hlhs

/-! ## Iterated Row-Deletion Double Counting -/

private theorem upperBoundRect_row_del {m n t u : ℕ} (hm : 1 ≤ m)
    (h : UpperBoundRect m n t u) : UpperBoundRect (m + 1) n t (((m + 1) * u) / m) := by
  intro M hfree
  have hrow : ∀ r₀ : Fin (m + 1), onesRect M ≤ rowDeg M r₀ + u := by
    intro r₀
    let M' : Fin m → Fin n → Bool := fun r c => M (r₀.succAbove r) c
    have hfree' : ¬ HasAllOnesRect t M' := by
      rintro ⟨rows, cols, hrc, hcc, hall⟩
      refine hfree ⟨rows.image r₀.succAbove, cols, ?_, hcc, ?_⟩
      · rw [Finset.card_image_of_injective _ (@Fin.succAbove_right_injective _ r₀)]
        exact hrc
      · intro r' hr' c hc
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
        exact hall r hr c hc
    have hu := h M' hfree'
    have hpart : onesRect M = rowDeg M r₀ + onesRect M' := by
      rw [← sum_rowDeg_eq_onesRect M, ← sum_rowDeg_eq_onesRect M']
      exact Fin.sum_univ_succAbove (rowDeg M) r₀
    omega
  have hsum : (m + 1) * onesRect M ≤ onesRect M + (m + 1) * u := by
    calc (m + 1) * onesRect M
        = ∑ _r₀ : Fin (m + 1), onesRect M := by simp
      _ ≤ ∑ r₀ : Fin (m + 1), (rowDeg M r₀ + u) := Finset.sum_le_sum fun r₀ _ => hrow r₀
      _ = (∑ r₀ : Fin (m + 1), rowDeg M r₀) + ∑ _r₀ : Fin (m + 1), u := Finset.sum_add_distrib
      _ = onesRect M + (m + 1) * u := by rw [sum_rowDeg_eq_onesRect]; simp
  have hmul : onesRect M * m ≤ (m + 1) * u := by
    have hstep : (m + 1) * onesRect M = m * onesRect M + onesRect M := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm (onesRect M) m]
    omega
  exact (Nat.le_div_iff_mul_le hm).mpr hmul

private def iterRowDel (m : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | s + 1, u => iterRowDel (m + 1) s (((m + 1) * u) / m)

private theorem upperBoundRect_iterRowDel : ∀ {m n t s u : ℕ}, 1 ≤ m →
    UpperBoundRect m n t u → UpperBoundRect (m + s) n t (iterRowDel m s u)
  | _, _, _, 0, _, _, h => h
  | m, n, t, s + 1, u, hm, h => by
    rw [show m + (s + 1) = (m + 1) + s by omega]
    exact upperBoundRect_iterRowDel (by omega) (upperBoundRect_row_del hm h)


/-! ## Davies–Gill–Horsley Inequality and Farkas / Branch-and-Bound Bounds -/

private theorem card_add_sdiff {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) :
    A.card + (B \ A).card = B.card := by
  have hdisj : Disjoint A (B \ A) :=
    Finset.disjoint_left.mpr fun _ hx hxs => (Finset.mem_sdiff.mp hxs).2 hx
  have hu := Finset.card_union_of_disjoint hdisj
  rw [Finset.union_sdiff_of_subset hAB] at hu
  exact hu.symm

private theorem colDeg_le {m n : ℕ} (M : Fin m → Fin n → Bool) (c : Fin n) :
    colDeg M c ≤ m := by
  simpa [colDeg, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun r : Fin m => M r c = true)

private theorem choose_mono_left {a b : ℕ} (c : ℕ) (h : a ≤ b) :
    Nat.choose a c ≤ Nat.choose b c := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
      cases c with
      | zero => simp
      | succ c =>
          rw [Nat.choose_succ_succ]
          exact Nat.le_trans ih (Nat.le_add_left _ _)

private theorem choose_three_right (n : ℕ) : Nat.choose n 3 = n * (n - 1) * (n - 2) / 6 := by
  have h6 : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
    induction n with
    | zero => rfl
    | succ k ih =>
        have h2 := Nat.choose_two_right k
        have heven : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          rcases Nat.mod_two_eq_zero_or_one k with hk | hk
          · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
            subst hm
            rw [Nat.mul_assoc 2 m (2 * m - 1), Nat.mul_div_cancel_left _ (by omega)]
          · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
            subst hm
            have hsub : 2 * m + 1 - 1 = 2 * m := by omega
            rw [hsub, Nat.mul_left_comm (2 * m + 1) 2 m, Nat.mul_div_cancel_left _ (by omega)]
        rw [Nat.choose_succ_succ, Nat.mul_add, ih, h2]
        have h3 : 6 * (k * (k - 1) / 2) = 3 * (k * (k - 1)) := by
          rw [show (6 : ℕ) = 3 * 2 by rfl, Nat.mul_assoc, heven]
        rw [h3]
        rcases k with _ | _ | m
        · rfl
        · rfl
        · change 3 * ((m + 2) * (m + 1)) + (m + 2) * (m + 1) * m =
              (m + 3) * (m + 2) * (m + 1)
          rw [Nat.mul_comm 3 ((m + 2) * (m + 1)), ← Nat.mul_add,
            Nat.mul_comm ((m + 2) * (m + 1)) (3 + m), ← Nat.mul_assoc,
            show 3 + m = m + 3 by omega]
  rw [← h6, Nat.mul_div_cancel_left _ (by omega)]

private def fastChoose (n k : ℕ) : ℕ := n.descFactorial k / Nat.factorial k

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = Nat.choose n k := by
  dsimp [fastChoose]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

private def dghD (t v k : ℕ) : ℕ := fastChoose (k - v) (t - v)
private def dghR (m t v : ℕ) : ℕ := (t - 1) * fastChoose (m - v) (t - v)
private def dghC (m t v k : ℕ) : ℕ := dghR m t v / dghD t v k
private def dghAlpha (m t v k : ℕ) : ℕ := dghR m t v % dghD t v k

private def dghCoeff (m t v k d : ℕ) : ℤ :=
  if d < k then
    ((fastChoose (d - v) (t - v) : ℤ) - (dghAlpha m t v k : ℤ)) * (fastChoose d v : ℤ)
  else
    ((dghD t v k : ℤ) - (dghAlpha m t v k : ℤ)) * (fastChoose d v : ℤ)

private def dghRHS (m t v k : ℕ) : ℤ :=
  (fastChoose m v : ℤ) * ((dghD t v k : ℤ) - (dghAlpha m t v k : ℤ)) * (dghC m t v k : ℤ)

private theorem dgh_ineq {m n t v k : ℕ} (ht : 1 ≤ t) (_hv : 1 ≤ v) (hvt : v < t)
    (htk : t ≤ k) (hkm : k ≤ m) {M : Fin m → Fin n → Bool}
    (hfree : ¬ HasAllOnesRect t M) :
    ∑ c : Fin n, dghCoeff m t v k (colDeg M c) ≤ dghRHS m t v k := by
  let D : ℕ := dghD t v k
  let R : ℕ := dghR m t v
  let c0 : ℕ := dghC m t v k
  let α : ℕ := dghAlpha m t v k
  have hD_pos : 0 < D := by
    dsimp [D, dghD]
    rw [fastChoose_eq]
    exact Nat.choose_pos (by omega)
  have hα_lt : α < D := Nat.mod_lt R hD_pos
  have hdiv_mod : D * c0 + α = R := by
    dsimp [c0, α, D, dghC, dghAlpha]
    exact Nat.div_add_mod R D
  let V : Finset (Finset (Fin m)) := Finset.univ.powersetCard v
  let commonCols (X : Finset (Fin m)) : Finset (Fin n) :=
    Finset.univ.filter fun c : Fin n => ∀ r ∈ X, M r c = true
  have hX_bound : ∀ X ∈ V,
      ∑ c ∈ commonCols X, Nat.choose (colDeg M c - v) (t - v) ≤ R := by
    intro X hX
    have hXcard : X.card = v := (Finset.mem_powersetCard.mp hX).2
    let SX : Finset (Finset (Fin m)) := (Finset.univ \ X).powersetCard (t - v)
    have hSX_card : SX.card = Nat.choose (m - v) (t - v) := by
      have hpart := card_add_sdiff (Finset.subset_univ X)
      have hcard_univ : (Finset.univ : Finset (Fin m)).card = m := by simp
      dsimp [SX]
      rw [Finset.card_powersetCard]
      congr 1
      omega
    have hpair : ∀ rows' ∈ SX,
        ((commonCols X).filter (fun c => ∀ r ∈ rows', M r c = true)).card ≤ t - 1 := by
      intro rows' hrows'
      have hsub := (Finset.mem_powersetCard.mp hrows').1
      have hrc' : rows'.card = t - v := (Finset.mem_powersetCard.mp hrows').2
      have hdisj : Disjoint X rows' :=
        Finset.disjoint_left.mpr fun r hr hr' => (Finset.mem_sdiff.mp (hsub hr')).2 hr
      have hcardU : (X ∪ rows').card = t := by
        rw [Finset.card_union_of_disjoint hdisj, hXcard, hrc']
        omega
      by_contra hlt
      have hge : t ≤ ((commonCols X).filter (fun c => ∀ r ∈ rows', M r c = true)).card := by
        omega
      obtain ⟨cols, hcols_sub, hcc⟩ := Finset.exists_subset_card_eq hge
      refine hfree ⟨X ∪ rows', cols, hcardU, hcc, fun r hr c hc => ?_⟩
      have hc' := Finset.mem_filter.mp (hcols_sub hc)
      rcases Finset.mem_union.mp hr with hrX | hr'
      · exact (Finset.mem_filter.mp hc'.1).2 r hrX
      · exact hc'.2 r hr'
    have hswap :
        ∑ rows' ∈ SX, ∑ c ∈ commonCols X, (if ∀ r ∈ rows', M r c = true then 1 else 0) =
          ∑ c ∈ commonCols X, ∑ rows' ∈ SX, (if ∀ r ∈ rows', M r c = true then 1 else 0) :=
      Finset.sum_comm
    have hlhs :
        ∑ rows' ∈ SX, ∑ c ∈ commonCols X, (if ∀ r ∈ rows', M r c = true then 1 else 0) ≤ R := by
      calc ∑ rows' ∈ SX, ∑ c ∈ commonCols X, (if ∀ r ∈ rows', M r c = true then 1 else 0)
          = ∑ rows' ∈ SX, ((commonCols X).filter (fun c => ∀ r ∈ rows', M r c = true)).card := by
              refine Finset.sum_congr rfl fun rows' _ => ?_
              rw [Finset.card_filter]
        _ ≤ ∑ _rows' ∈ SX, (t - 1) := Finset.sum_le_sum fun rows' hrows' => hpair rows' hrows'
        _ = SX.card * (t - 1) := by simp
        _ = R := by
              dsimp [R, dghR]
              rw [hSX_card, fastChoose_eq, Nat.mul_comm]
    have hrhs :
        ∑ c ∈ commonCols X, ∑ rows' ∈ SX, (if ∀ r ∈ rows', M r c = true then 1 else 0) =
          ∑ c ∈ commonCols X, Nat.choose (colDeg M c - v) (t - v) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [← Finset.card_filter]
      let colRows : Finset (Fin m) := Finset.univ.filter fun r : Fin m => M r c = true
      have hX_sub : X ⊆ colRows := by
        intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hc).2 r hr⟩
      have hdiff_card : (colRows \ X).card = colDeg M c - v := by
        have hpart := card_add_sdiff hX_sub
        have hcol_card : colRows.card = colDeg M c := rfl
        omega
      have hset :
          SX.filter (fun rows' => ∀ r ∈ rows', M r c = true) =
            (colRows \ X).powersetCard (t - v) := by
        ext rows'
        simp only [SX, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_sdiff, Finset.mem_univ, true_and, colRows]
        constructor
        · rintro ⟨⟨h1, hcard⟩, h2⟩
          exact ⟨fun r hr => ⟨h2 r hr, h1 hr⟩, hcard⟩
        · rintro ⟨h1, hcard⟩
          exact ⟨⟨fun r hr => (h1 hr).2, hcard⟩, fun r hr => (h1 hr).1⟩
      rw [hset, Finset.card_powersetCard, hdiff_card]
    rw [← hrhs, ← hswap]
    exact hlhs
  let g (d : ℕ) : ℤ :=
    if d < k then (fastChoose (d - v) (t - v) : ℤ) - (α : ℤ) else (D : ℤ) - (α : ℤ)
  have hX_int : ∀ X ∈ V,
      ∑ c ∈ commonCols X, g (colDeg M c) ≤ ((D : ℤ) - (α : ℤ)) * (c0 : ℤ) := by
    intro X hX
    have hnat := hX_bound X hX
    let deficit (c : Fin n) : ℤ :=
      if colDeg M c < k then (D : ℤ) - (Nat.choose (colDeg M c - v) (t - v) : ℤ) else 0
    have hdef_nonneg : ∀ c : Fin n, 0 ≤ deficit c := by
      intro c
      dsimp [deficit]
      split_ifs with hlt
      · have hch : Nat.choose (colDeg M c - v) (t - v) ≤ D := by
          dsimp [D, dghD]
          rw [fastChoose_eq]
          exact choose_mono_left (t - v) (by omega)
        omega
      · exact le_refl 0
    have hterm_le : ∀ c : Fin n,
        (D : ℤ) - deficit c ≤ (Nat.choose (colDeg M c - v) (t - v) : ℤ) := by
      intro c
      dsimp [deficit]
      split_ifs with hlt
      · omega
      · have hch : D ≤ Nat.choose (colDeg M c - v) (t - v) := by
          dsimp [D, dghD]
          rw [fastChoose_eq]
          exact choose_mono_left (t - v) (by omega)
        omega
    have hsum_def_nonneg : 0 ≤ ∑ c ∈ commonCols X, deficit c :=
      Finset.sum_nonneg fun c _ => hdef_nonneg c
    have hboundZ :
        ((commonCols X).card : ℤ) * (D : ℤ) - (∑ c ∈ commonCols X, deficit c) ≤
          (D : ℤ) * (c0 : ℤ) + (α : ℤ) := by
      have hsum_le :
          ∑ c ∈ commonCols X, ((D : ℤ) - deficit c) ≤
            ∑ c ∈ commonCols X, (Nat.choose (colDeg M c - v) (t - v) : ℤ) :=
        Finset.sum_le_sum fun c _ => hterm_le c
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hcast :
          (∑ c ∈ commonCols X, (Nat.choose (colDeg M c - v) (t - v) : ℤ)) ≤ (R : ℤ) := by
        exact_mod_cast hnat
      have hR_eq : (R : ℤ) = (D : ℤ) * (c0 : ℤ) + (α : ℤ) := by
        exact_mod_cast hdiv_mod.symm
      omega
    have hdeg_g :
        ∑ c ∈ commonCols X, g (colDeg M c) =
          ((D : ℤ) - (α : ℤ)) * ((commonCols X).card : ℤ) - ∑ c ∈ commonCols X, deficit c := by
      have hpt : ∀ c : Fin n, g (colDeg M c) = ((D : ℤ) - (α : ℤ)) - deficit c := by
        intro c
        dsimp [g, deficit]
        split_ifs
        · rw [fastChoose_eq]; omega
        · omega
      calc ∑ c ∈ commonCols X, g (colDeg M c)
          = ∑ c ∈ commonCols X, (((D : ℤ) - (α : ℤ)) - deficit c) :=
              Finset.sum_congr rfl fun c _ => hpt c
        _ = (∑ _c ∈ commonCols X, ((D : ℤ) - (α : ℤ))) - ∑ c ∈ commonCols X, deficit c :=
              Finset.sum_sub_distrib (f := fun _ => ((D : ℤ) - (α : ℤ))) (g := deficit)
        _ = ((D : ℤ) - (α : ℤ)) * ((commonCols X).card : ℤ) - ∑ c ∈ commonCols X, deficit c := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hdeg_g]
    by_cases hle : ((commonCols X).card : ℤ) ≤ (c0 : ℤ)
    · have hDα : 0 ≤ (D : ℤ) - (α : ℤ) := by omega
      have hmul : ((D : ℤ) - (α : ℤ)) * ((commonCols X).card : ℤ) ≤ ((D : ℤ) - (α : ℤ)) * (c0 : ℤ) :=
        Int.mul_le_mul_of_nonneg_left hle hDα
      omega
    · have hge1 : 1 ≤ ((commonCols X).card : ℤ) - (c0 : ℤ) := by omega
      have hα_nonneg : (0 : ℤ) ≤ (α : ℤ) := by omega
      have hα_mul : (α : ℤ) ≤ (α : ℤ) * (((commonCols X).card : ℤ) - (c0 : ℤ)) := by
        simpa [Int.mul_one] using Int.mul_le_mul_of_nonneg_left hge1 hα_nonneg
      have hdiff_mul :
          (((commonCols X).card : ℤ) - (c0 : ℤ)) * (D : ℤ) =
            ((commonCols X).card : ℤ) * (D : ℤ) - (D : ℤ) * (c0 : ℤ) := by
        rw [Int.sub_mul, Int.mul_comm (c0 : ℤ) (D : ℤ)]
      have hgap :
          ((D : ℤ) - (α : ℤ)) * (((commonCols X).card : ℤ) - (c0 : ℤ)) ≤
            ∑ c ∈ commonCols X, deficit c := by
        rw [Int.sub_mul, Int.mul_comm (D : ℤ), hdiff_mul]
        omega
      rw [Int.mul_sub] at hgap
      omega
  have hsum_V :
      ∑ X ∈ V, ∑ c ∈ commonCols X, g (colDeg M c) ≤ dghRHS m t v k := by
    calc ∑ X ∈ V, ∑ c ∈ commonCols X, g (colDeg M c)
        ≤ ∑ _X ∈ V, ((D : ℤ) - (α : ℤ)) * (c0 : ℤ) :=
            Finset.sum_le_sum fun X hX => hX_int X hX
      _ = (V.card : ℤ) * (((D : ℤ) - (α : ℤ)) * (c0 : ℤ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = dghRHS m t v k := by
            dsimp [dghRHS, D, α, c0]
            have hVc : V.card = fastChoose m v := by
              rw [fastChoose_eq]
              simp [V, Finset.card_powersetCard]
            rw [hVc, Int.mul_assoc]
  have hswap_V :
      ∑ X ∈ V, ∑ c ∈ commonCols X, g (colDeg M c) =
        ∑ c : Fin n, dghCoeff m t v k (colDeg M c) := by
    have hsplit : ∀ X ∈ V,
        ∑ c ∈ commonCols X, g (colDeg M c) =
          ∑ c : Fin n, (if ∀ r ∈ X, M r c = true then g (colDeg M c) else 0) := by
      intro X _
      rw [← Finset.sum_filter]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hfilt :
        V.filter (fun X => ∀ r ∈ X, M r c = true) =
          (Finset.univ.filter fun r : Fin m => M r c = true).powersetCard v := by
      ext X
      simp only [V, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hcard⟩, hM⟩ =>
          ⟨fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, hM r hr⟩, hcard⟩,
        fun ⟨hsub, hcard⟩ =>
          ⟨⟨Finset.subset_univ _, hcard⟩, fun r hr => (Finset.mem_filter.mp (hsub hr)).2⟩⟩
    have hcard_c : (V.filter (fun X => ∀ r ∈ X, M r c = true)).card = fastChoose (colDeg M c) v := by
      rw [hfilt, Finset.card_powersetCard, fastChoose_eq]
      rfl
    calc ∑ X ∈ V, (if ∀ r ∈ X, M r c = true then g (colDeg M c) else 0)
        = ∑ _X ∈ V.filter (fun X => ∀ r ∈ X, M r c = true), g (colDeg M c) := by
            rw [← Finset.sum_filter]
      _ = (fastChoose (colDeg M c) v : ℤ) * g (colDeg M c) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_c]
      _ = dghCoeff m t v k (colDeg M c) := by
            dsimp [dghCoeff, g, D, α]
            split_ifs <;> rw [Int.mul_comm]
  rw [← hswap_V]
  exact hsum_V

private inductive ColCon : Type
  | base (t : ℕ)
  | dgh (t v k : ℕ)
  | tailLe (lo : ℕ) (B : ℤ)
  | tailGe (lo : ℕ) (B : ℤ)
  | eqLe (d0 : ℕ) (B : ℤ)
  | eqGe (d0 : ℕ) (B : ℤ)

private def colConCoeff (m : ℕ) : ColCon → ℕ → ℤ
  | .base t, d => (fastChoose d t : ℤ)
  | .dgh t v k, d => dghCoeff m t v k d
  | .tailLe lo _, d => if lo ≤ d then 1 else 0
  | .tailGe lo _, d => if lo ≤ d then -1 else 0
  | .eqLe d0 _, d => if d = d0 then 1 else 0
  | .eqGe d0 _, d => if d = d0 then -1 else 0

private def colConRHS (m : ℕ) : ColCon → ℤ
  | .base t => ((t - 1 : ℕ) * fastChoose m t : ℤ)
  | .dgh t v k => dghRHS m t v k
  | .tailLe _ B => B
  | .tailGe _ B => -(B + 1)
  | .eqLe _ B => B
  | .eqGe _ B => -(B + 1)

private def colConValid {m n : ℕ} (t : ℕ) (M : Fin m → Fin n → Bool) : ColCon → Prop
  | .base t' => t' = t ∧ 1 ≤ t
  | .dgh t' v k => t' = t ∧ 1 ≤ t ∧ 1 ≤ v ∧ v < t ∧ t ≤ k ∧ k ≤ m
  | .tailLe lo B => (∑ c : Fin n, if lo ≤ colDeg M c then (1 : ℤ) else 0) ≤ B
  | .tailGe lo B => B + 1 ≤ ∑ c : Fin n, if lo ≤ colDeg M c then (1 : ℤ) else 0
  | .eqLe d0 B => (∑ c : Fin n, if colDeg M c = d0 then (1 : ℤ) else 0) ≤ B
  | .eqGe d0 B => B + 1 ≤ ∑ c : Fin n, if colDeg M c = d0 then (1 : ℤ) else 0

private theorem sum_colConCoeff_le {m n t : ℕ} {M : Fin m → Fin n → Bool}
    (hfree : ¬ HasAllOnesRect t M) {con : ColCon} (hval : colConValid t M con) :
    ∑ c : Fin n, colConCoeff m con (colDeg M c) ≤ colConRHS m con := by
  cases con with
  | base t' =>
      rcases hval with ⟨rfl, ht⟩
      have h := sum_choose_colDeg_le ht hfree
      have hcast :
          (∑ c : Fin n, (Nat.choose (colDeg M c) t' : ℤ)) ≤
            (((t' - 1) * Nat.choose m t' : ℕ) : ℤ) := by
        exact_mod_cast h
      simpa [colConCoeff, colConRHS, fastChoose_eq, Nat.cast_mul] using hcast
  | dgh t' v k =>
      rcases hval with ⟨rfl, ht, hv, hvt, htk, hkm⟩
      exact dgh_ineq ht hv hvt htk hkm hfree
  | tailLe lo B => exact hval
  | tailGe lo B =>
      dsimp [colConValid] at hval
      have hpt : (∑ c : Fin n, colConCoeff m (.tailGe lo B) (colDeg M c)) =
          -(∑ c : Fin n, if lo ≤ colDeg M c then (1 : ℤ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [colConCoeff]
        split_ifs <;> omega
      rw [hpt]
      dsimp [colConRHS]
      omega
  | eqLe d0 B => exact hval
  | eqGe d0 B =>
      dsimp [colConValid] at hval
      have hpt : (∑ c : Fin n, colConCoeff m (.eqGe d0 B) (colDeg M c)) =
          -(∑ c : Fin n, if colDeg M c = d0 then (1 : ℤ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [colConCoeff]
        split_ifs <;> omega
      rw [hpt]
      dsimp [colConRHS]
      omega

private def checkDegRange (m : ℕ) (lam_deg lam_n : ℤ) (items : List (ℤ × ColCon)) : ℕ → Bool
  | 0 => decide (lam_deg * 0 + lam_n ≤ (items.map fun p => p.1 * colConCoeff m p.2 0).sum)
  | d + 1 =>
      decide (lam_deg * ((d + 1 : ℕ) : ℤ) + lam_n ≤
          (items.map fun p => p.1 * colConCoeff m p.2 (d + 1)).sum) &&
        checkDegRange m lam_deg lam_n items d

private theorem forall_le_of_checkDegRange {m : ℕ} {lam_deg lam_n : ℤ}
    {items : List (ℤ × ColCon)} :
    ∀ k : ℕ, checkDegRange m lam_deg lam_n items k = true →
      ∀ d : ℕ, d ≤ k →
        lam_deg * (d : ℤ) + lam_n ≤ (items.map fun p => p.1 * colConCoeff m p.2 d).sum
  | 0, h, d, hd => by
      have hd0 : d = 0 := by omega
      subst hd0
      simpa [checkDegRange] using h
  | k + 1, h, d, hd => by
      simp only [checkDegRange, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases Nat.eq_or_lt_of_le hd with rfl | hlt
      · exact h.1
      · exact forall_le_of_checkDegRange k h.2 d (by omega)

private theorem farkas_leaf_contradiction {m n t U : ℕ} {M : Fin m → Fin n → Bool}
    (hfree : ¬ HasAllOnesRect t M)
    (lam_deg lam_n : ℤ) (hld : 0 ≤ lam_deg)
    (hU : (U : ℤ) ≤ (onesRect M : ℤ))
    (items : List (ℤ × ColCon))
    (hitems : ∀ p ∈ items, 0 ≤ p.1 ∧ colConValid t M p.2)
    (hdeg : checkDegRange m lam_deg lam_n items m = true)
    (hrhs : (items.map fun p => p.1 * colConRHS m p.2).sum < lam_deg * (U : ℤ) + lam_n * (n : ℤ)) :
    False := by
  have hcol : ∀ d : ℕ, d ≤ m →
      lam_deg * (d : ℤ) + lam_n ≤ (items.map fun p => p.1 * colConCoeff m p.2 d).sum :=
    forall_le_of_checkDegRange m hdeg
  have hsum_deg :
      lam_deg * (onesRect M : ℤ) + lam_n * (n : ℤ) ≤
        ∑ c : Fin n, (items.map fun p => p.1 * colConCoeff m p.2 (colDeg M c)).sum := by
    calc lam_deg * (onesRect M : ℤ) + lam_n * (n : ℤ)
        = lam_deg * (∑ c : Fin n, (colDeg M c : ℤ)) + lam_n * (∑ _c : Fin n, (1 : ℤ)) := by
            have hones : (onesRect M : ℤ) = ∑ c : Fin n, (colDeg M c : ℤ) := by
              rw [← sum_colDeg_eq_onesRect M, Nat.cast_sum]
            have hn : (n : ℤ) = ∑ _c : Fin n, (1 : ℤ) := by simp
            rw [hones, hn]
      _ = ∑ c : Fin n, (lam_deg * (colDeg M c : ℤ) + lam_n) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => by rw [Int.mul_one]
      _ ≤ ∑ c : Fin n, (items.map fun p => p.1 * colConCoeff m p.2 (colDeg M c)).sum :=
            Finset.sum_le_sum fun c _ => hcol (colDeg M c) (colDeg_le M c)
  have hsum_swap :
      ∀ L : List (ℤ × ColCon), (∀ p ∈ L, 0 ≤ p.1 ∧ colConValid t M p.2) →
        ∑ c : Fin n, (L.map fun p => p.1 * colConCoeff m p.2 (colDeg M c)).sum ≤
          (L.map fun p => p.1 * colConRHS m p.2).sum := by
    intro L
    induction L with
    | nil =>
        intro _
        simp
    | cons p ps ih =>
        intro hp
        have hp0 := hp p (by simp)
        have hps : ∀ q ∈ ps, 0 ≤ q.1 ∧ colConValid t M q.2 := fun q hq => hp q (by simp [hq])
        have htail := sum_colConCoeff_le hfree hp0.2
        have hhead : ∑ c : Fin n, p.1 * colConCoeff m p.2 (colDeg M c) ≤ p.1 * colConRHS m p.2 := by
          rw [← Finset.mul_sum]
          exact Int.mul_le_mul_of_nonneg_left htail hp0.1
        simp only [List.map_cons, List.sum_cons]
        rw [Finset.sum_add_distrib]
        exact add_le_add hhead (ih hps)
  have hcomb := le_trans hsum_deg (hsum_swap items hitems)
  have hU_mul : lam_deg * (U : ℤ) ≤ lam_deg * (onesRect M : ℤ) :=
    Int.mul_le_mul_of_nonneg_left hU hld
  omega

private def checkStaticItem (m t : ℕ) : ColCon → Bool
  | .base t' => decide (t' = t ∧ 1 ≤ t)
  | .dgh t' v k => decide (t' = t ∧ 1 ≤ t ∧ 1 ≤ v ∧ v < t ∧ t ≤ k ∧ k ≤ m)
  | _ => false

private theorem colConValid_of_checkStaticItem {m n t : ℕ} {M : Fin m → Fin n → Bool}
    {con : ColCon} (h : checkStaticItem m t con = true) : colConValid t M con := by
  cases con with
  | base t' => simpa [checkStaticItem, colConValid] using h
  | dgh t' v k => simpa [checkStaticItem, colConValid] using h
  | tailLe => simp [checkStaticItem] at h
  | tailGe => simp [checkStaticItem] at h
  | eqLe => simp [checkStaticItem] at h
  | eqGe => simp [checkStaticItem] at h

private def checkLPCert (m n t U : ℕ) (lam_deg lam_n : ℤ) (items : List (ℤ × ColCon)) : Bool :=
  decide (0 ≤ lam_deg) &&
  items.all (fun p => decide (0 ≤ p.1) && checkStaticItem m t p.2) &&
  checkDegRange m lam_deg lam_n items m &&
  decide ((items.map fun p => p.1 * colConRHS m p.2).sum < lam_deg * (U : ℤ) + lam_n * (n : ℤ))

private theorem upperBoundRect_of_checkLPCert {m n t U u : ℕ} (hu : U = u + 1)
    (lam_deg lam_n : ℤ) (items : List (ℤ × ColCon))
    (hcert : checkLPCert m n t U lam_deg lam_n items = true) :
    UpperBoundRect m n t u := by
  intro M hfree
  by_contra hlt
  have hU : (U : ℤ) ≤ (onesRect M : ℤ) := by omega
  simp only [checkLPCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨hld, hall⟩, hdeg⟩, hrhs⟩
  refine farkas_leaf_contradiction hfree lam_deg lam_n hld hU items ?_ hdeg hrhs
  intro p hp
  have hp' := hall p hp
  exact ⟨hp'.1, colConValid_of_checkStaticItem hp'.2⟩


/-! ## Davies–Gill–Horsley LP Upper Bounds -/

private theorem lp_cert {n t U u : ℕ} (hu : U = u + 1) (lam_deg lam_n : ℤ)
    (items : List (ℤ × ColCon))
    (hcert : checkLPCert n n t U lam_deg lam_n items = true) : UpperBound n t u :=
  upperBound_of_rect (upperBoundRect_of_checkLPCert hu lam_deg lam_n items hcert)

private theorem lp_del_cert {m n t steps U u u_out : ℕ} (hm : 1 ≤ m) (hadd : m + steps = n)
    (hu : U = u + 1) (hdel : iterRowDel m steps u = u_out) (lam_deg lam_n : ℤ)
    (items : List (ℤ × ColCon))
    (hcert : checkLPCert m n t U lam_deg lam_n items = true) : UpperBound n t u_out := by
  subst hadd hdel
  exact upperBound_of_rect
    (upperBoundRect_iterRowDel hm (upperBoundRect_of_checkLPCert hu lam_deg lam_n items hcert))

public theorem upper_34_2_211 : UpperBound 34 2 211 :=
  lp_cert rfl 32 (-105) [(5, .base 2), (1, .dgh 2 1 6)] rfl

public theorem upper_36_2_230 : UpperBound 36 2 230 :=
  lp_del_cert (m := 35) (steps := 1) (u := 224) (by omega) (by omega) rfl rfl
    31 (-105) [(5, .base 2), (1, .dgh 2 1 6)] rfl

public theorem upper_9_2_29 : UpperBound 9 2 29 :=
  lp_del_cert (m := 8) (steps := 1) (u := 26) (by omega) (by omega) rfl rfl
    7 (-12) [(2, .base 2), (1, .dgh 2 1 3)] rfl

public theorem upper_8_3_42 : UpperBound 8 3 42 :=
  lp_del_cert (m := 7) (steps := 1) (u := 37) (by omega) (by omega) rfl rfl
    20 (-70) [(1, .base 3), (1, .dgh 3 2 5)] rfl

/-! ## Asymmetric K_{s,t}-free Recursive Neighborhood-Load Farkas LP Upper Bounds -/

private def HasAllOnesAsym {m n : ℕ} (s t : ℕ) (M : Fin m → Fin n → Bool) : Prop :=
  ∃ rows : Finset (Fin m), ∃ cols : Finset (Fin n),
    rows.card = s ∧ cols.card = t ∧ ∀ r ∈ rows, ∀ c ∈ cols, M r c = true

private def UpperBoundAsym (m n s t u : ℕ) : Prop :=
  ∀ M : Fin m → Fin n → Bool, ¬ HasAllOnesAsym s t M → onesRect M ≤ u

private theorem upperBound_of_asym {n t u : ℕ} (h : UpperBoundAsym n n t t u) :
    UpperBound n t u := by
  intro M hfree
  exact h M (fun ⟨rows, cols, hr, hc, hM⟩ => hfree ⟨rows, cols, hr, hc, hM⟩)

private theorem upperBoundAsym_of_dgh22 {m n u : ℕ} (h : UpperBoundRect m n 2 u) :
    UpperBoundAsym m n 2 2 u := by
  intro M hfree
  exact h M (fun ⟨rows, cols, hr, hc, hM⟩ => hfree ⟨rows, cols, hr, hc, hM⟩)

private theorem rowDeg_le {m n : ℕ} (M : Fin m → Fin n → Bool) (r : Fin m) :
    rowDeg M r ≤ n := by
  simpa [rowDeg, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun c : Fin n => M r c = true)

private theorem onesRect_transpose {m n : ℕ} (M : Fin m → Fin n → Bool) :
    onesRect (fun c r => M r c) = onesRect M := by
  rw [← sum_rowDeg_eq_onesRect, ← sum_colDeg_eq_onesRect]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem upperBoundAsym_transpose {m n s t u : ℕ} (h : UpperBoundAsym m n s t u) :
    UpperBoundAsym n m t s u := by
  intro M hfree
  have hfreeT : ¬ HasAllOnesAsym s t (fun r c => M c r) := by
    rintro ⟨rows, cols, hr, hc, hall⟩
    exact hfree ⟨cols, rows, hc, hr, fun c hc' r hr' => hall r hr' c hc'⟩
  have hu := h (fun r c => M c r) hfreeT
  simpa [onesRect_transpose] using hu

private theorem upperBoundAsym_trivial (m n s t : ℕ) : UpperBoundAsym m n s t (m * n) := by
  intro M _
  calc onesRect M
      = ∑ r : Fin m, rowDeg M r := (sum_rowDeg_eq_onesRect M).symm
    _ ≤ ∑ _r : Fin m, n := Finset.sum_le_sum fun r _ => rowDeg_le M r
    _ = m * n := by simp

private theorem upperBoundAsym_base_left (m n t : ℕ) :
    UpperBoundAsym m n 1 t (m * (t - 1)) := by
  intro M hfree
  have hrow : ∀ r : Fin m, rowDeg M r ≤ t - 1 := by
    intro r
    by_contra hlt
    have hge : t ≤ (Finset.univ.filter fun c : Fin n => M r c = true).card := by
      change t ≤ rowDeg M r at *
      omega
    obtain ⟨cols, hsub, hcc⟩ := Finset.exists_subset_card_eq hge
    refine hfree ⟨{r}, cols, Finset.card_singleton r, hcc, fun r' hr' c hc => ?_⟩
    rw [Finset.mem_singleton.mp hr']
    exact (Finset.mem_filter.mp (hsub hc)).2
  calc onesRect M
      = ∑ r : Fin m, rowDeg M r := (sum_rowDeg_eq_onesRect M).symm
    _ ≤ ∑ _r : Fin m, (t - 1) := Finset.sum_le_sum fun r _ => hrow r
    _ = m * (t - 1) := by simp

private theorem upperBoundAsym_base_right (m n s : ℕ) :
    UpperBoundAsym m n s 1 (n * (s - 1)) :=
  upperBoundAsym_transpose (upperBoundAsym_base_left n m s)

private theorem sum_choose_colDeg_asym_le {m n s t : ℕ} (ht : 1 ≤ t) {M : Fin m → Fin n → Bool}
    (hfree : ¬ HasAllOnesAsym s t M) :
    ∑ c : Fin n, Nat.choose (colDeg M c) s ≤ (t - 1) * Nat.choose m s := by
  let T : Finset (Finset (Fin m)) := Finset.univ.powersetCard s
  have hcol_le : ∀ rows ∈ T,
      (Finset.univ.filter fun c : Fin n => ∀ r ∈ rows, M r c = true).card ≤ t - 1 := by
    intro rows hrows
    have hrc : rows.card = s := (Finset.mem_powersetCard.mp hrows).2
    by_contra hlt
    have hge : t ≤ (Finset.univ.filter fun c : Fin n => ∀ r ∈ rows, M r c = true).card := by
      omega
    obtain ⟨cols, hsub, hcc⟩ := Finset.exists_subset_card_eq hge
    refine hfree ⟨rows, cols, hrc, hcc, fun r hr c hc => ?_⟩
    exact (Finset.mem_filter.mp (hsub hc)).2 r hr
  have hswap :
      ∑ rows ∈ T, ∑ c : Fin n, (if ∀ r ∈ rows, M r c = true then 1 else 0) =
        ∑ c : Fin n, ∑ rows ∈ T, (if ∀ r ∈ rows, M r c = true then 1 else 0) :=
    Finset.sum_comm
  have hlhs :
      ∑ rows ∈ T, ∑ c : Fin n, (if ∀ r ∈ rows, M r c = true then 1 else 0) ≤
        (t - 1) * Nat.choose m s := by
    calc ∑ rows ∈ T, ∑ c : Fin n, (if ∀ r ∈ rows, M r c = true then 1 else 0)
        = ∑ rows ∈ T, (Finset.univ.filter fun c : Fin n => ∀ r ∈ rows, M r c = true).card := by
            refine Finset.sum_congr rfl fun rows _ => ?_
            rw [Finset.card_filter]
      _ ≤ ∑ _rows ∈ T, (t - 1) := Finset.sum_le_sum fun rows hrows => hcol_le rows hrows
      _ = T.card * (t - 1) := by simp
      _ = (t - 1) * Nat.choose m s := by
            simp only [T, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.mul_comm _ _
  have hrhs :
      ∑ c : Fin n, ∑ rows ∈ T, (if ∀ r ∈ rows, M r c = true then 1 else 0) =
        ∑ c : Fin n, Nat.choose (colDeg M c) s := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.card_filter]
    have hset :
        T.filter (fun rows => ∀ r ∈ rows, M r c = true) =
          (Finset.univ.filter fun r : Fin m => M r c = true).powersetCard s := by
      ext rows
      simp only [T, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hcard⟩, hM⟩ =>
          ⟨fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, hM r hr⟩, hcard⟩,
        fun ⟨hsub, hcard⟩ =>
          ⟨⟨Finset.subset_univ _, hcard⟩, fun r hr => (Finset.mem_filter.mp (hsub hr)).2⟩⟩
    rw [hset, Finset.card_powersetCard]
    rfl
  rw [← hrhs, ← hswap]
  exact hlhs

private theorem sum_choose_rowDeg_asym_le {m n s t : ℕ} (hs : 1 ≤ s) {M : Fin m → Fin n → Bool}
    (hfree : ¬ HasAllOnesAsym s t M) :
    ∑ r : Fin m, Nat.choose (rowDeg M r) t ≤ (s - 1) * Nat.choose n t := by
  have hfreeT : ¬ HasAllOnesAsym t s (fun c r => M r c) := by
    rintro ⟨cols, rows, hc, hr, hall⟩
    exact hfree ⟨rows, cols, hr, hc, fun r hr' c hc' => hall c hc' r hr'⟩
  have h := sum_choose_colDeg_asym_le hs hfreeT
  exact h

private def romanFormulaAsym (m n s t k : ℕ) : ℕ :=
  ((t - 1) * fastChoose m s + n * ((s - 1) * fastChoose (k + 1) s)) / fastChoose k (s - 1)

private theorem upperBoundAsym_roman (m n s t k : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (hk : s - 1 ≤ k) :
    UpperBoundAsym m n s t (romanFormulaAsym m n s t k) := by
  intro M hfree
  have hstars := sum_choose_colDeg_asym_le ht hfree
  have hconv :
      Nat.choose k (s - 1) * onesRect M ≤
        (t - 1) * Nat.choose m s + n * ((s - 1) * Nat.choose (k + 1) s) := by
    calc Nat.choose k (s - 1) * onesRect M
        = Nat.choose k (s - 1) * ∑ c : Fin n, colDeg M c := by rw [sum_colDeg_eq_onesRect]
      _ = ∑ c : Fin n, Nat.choose k (s - 1) * colDeg M c := Finset.mul_sum _ _ _
      _ ≤ ∑ c : Fin n, (Nat.choose (colDeg M c) s + (s - 1) * Nat.choose (k + 1) s) :=
            Finset.sum_le_sum fun c _ => roman_convexity k s (colDeg M c) hs
      _ = (∑ c : Fin n, Nat.choose (colDeg M c) s) + n * ((s - 1) * Nat.choose (k + 1) s) := by
            rw [Finset.sum_add_distrib]
            simp
      _ ≤ (t - 1) * Nat.choose m s + n * ((s - 1) * Nat.choose (k + 1) s) :=
            Nat.add_le_add_right hstars _
  have hpos : 0 < Nat.choose k (s - 1) := Nat.choose_pos hk
  have hdiv :
      onesRect M ≤
        ((t - 1) * Nat.choose m s + n * ((s - 1) * Nat.choose (k + 1) s)) / Nat.choose k (s - 1) :=
    (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hconv)
  simpa [romanFormulaAsym, fastChoose_eq] using hdiv

private def minRomanAux (m n s t lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => minRomanAux m n s t lo k (min acc (romanFormulaAsym m n s t (lo + k)))

private theorem upperBoundAsym_minRomanAux (m n s t lo : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hlo : s - 1 ≤ lo) :
    ∀ steps acc, UpperBoundAsym m n s t acc →
      UpperBoundAsym m n s t (minRomanAux m n s t lo steps acc)
  | 0, acc, hacc => hacc
  | k + 1, acc, hacc => by
      refine upperBoundAsym_minRomanAux m n s t lo hs ht hlo k _ ?_
      intro M hfree
      exact le_min_iff.mpr
        ⟨hacc M hfree, upperBoundAsym_roman m n s t (lo + k) hs ht (by omega) M hfree⟩

private def romanBestAsym (m n s t : ℕ) : ℕ :=
  let b0 := m * n
  let b1 := if s = 1 then min b0 (m * (t - 1)) else b0
  let b2 := if t = 1 then min b1 (n * (s - 1)) else b1
  let b3 := if 2 ≤ s ∧ 1 ≤ t ∧ s - 1 ≤ m then
      minRomanAux m n s t (s - 1) (m - (s - 1) + 1) b2
    else b2
  if 2 ≤ t ∧ 1 ≤ s ∧ t - 1 ≤ n then
    minRomanAux n m t s (t - 1) (n - (t - 1) + 1) b3
  else b3

private theorem upperBoundAsym_min {m n s t a b : ℕ}
    (ha : UpperBoundAsym m n s t a) (hb : UpperBoundAsym m n s t b) :
    UpperBoundAsym m n s t (min a b) :=
  fun M hfree => le_min_iff.mpr ⟨ha M hfree, hb M hfree⟩

private theorem upperBoundAsym_romanBest (m n s t : ℕ) :
    UpperBoundAsym m n s t (romanBestAsym m n s t) := by
  dsimp [romanBestAsym]
  let b0 := m * n
  let b1 := if s = 1 then min b0 (m * (t - 1)) else b0
  let b2 := if t = 1 then min b1 (n * (s - 1)) else b1
  let b3 := if 2 ≤ s ∧ 1 ≤ t ∧ s - 1 ≤ m then
      minRomanAux m n s t (s - 1) (m - (s - 1) + 1) b2
    else b2
  have hb0 : UpperBoundAsym m n s t b0 := upperBoundAsym_trivial m n s t
  have hb1 : UpperBoundAsym m n s t b1 := by
    dsimp [b1]
    by_cases hs1 : s = 1
    · simp only [hs1, ↓reduceIte]; subst hs1; exact upperBoundAsym_min hb0 (upperBoundAsym_base_left m n t)
    · simp only [hs1, ↓reduceIte]; exact hb0
  have hb2 : UpperBoundAsym m n s t b2 := by
    dsimp [b2]
    by_cases ht1 : t = 1
    · simp only [ht1, ↓reduceIte]; subst ht1; exact upperBoundAsym_min hb1 (upperBoundAsym_base_right m n s)
    · simp only [ht1, ↓reduceIte]; exact hb1
  have hb3 : UpperBoundAsym m n s t b3 := by
    dsimp [b3]
    by_cases hc : 2 ≤ s ∧ 1 ≤ t ∧ s - 1 ≤ m
    · simp only [hc]
      exact upperBoundAsym_minRomanAux m n s t (s - 1) (by omega) hc.2.1 (le_refl _)
        (m - (s - 1) + 1) b2 hb2
    · simp only [hc, ↓reduceIte]; exact hb2
  change UpperBoundAsym m n s t
    (if 2 ≤ t ∧ 1 ≤ s ∧ t - 1 ≤ n then
      minRomanAux n m t s (t - 1) (n - (t - 1) + 1) b3
     else b3)
  by_cases hc2 : 2 ≤ t ∧ 1 ≤ s ∧ t - 1 ≤ n
  · simp only [hc2]
    exact upperBoundAsym_transpose
      (upperBoundAsym_minRomanAux n m t s (t - 1) (by omega) hc2.2.1 (le_refl _)
        (n - (t - 1) + 1) b3 (upperBoundAsym_transpose hb3))
  · simp only [hc2, ↓reduceIte]; exact hb3

private theorem upperBoundAsym_row_del {m n s t u : ℕ} (hm : 1 ≤ m)
    (h : UpperBoundAsym m n s t u) :
    UpperBoundAsym (m + 1) n s t (((m + 1) * u) / m) := by
  intro M hfree
  have hrow : ∀ r₀ : Fin (m + 1), onesRect M ≤ rowDeg M r₀ + u := by
    intro r₀
    let M' : Fin m → Fin n → Bool := fun r c => M (r₀.succAbove r) c
    have hfree' : ¬ HasAllOnesAsym s t M' := by
      rintro ⟨rows, cols, hrc, hcc, hall⟩
      refine hfree ⟨rows.image r₀.succAbove, cols, ?_, hcc, ?_⟩
      · rw [Finset.card_image_of_injective _ (@Fin.succAbove_right_injective _ r₀)]
        exact hrc
      · intro r' hr' c hc
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
        exact hall r hr c hc
    have hu := h M' hfree'
    have hpart : onesRect M = rowDeg M r₀ + onesRect M' := by
      rw [← sum_rowDeg_eq_onesRect M, ← sum_rowDeg_eq_onesRect M']
      exact Fin.sum_univ_succAbove (rowDeg M) r₀
    omega
  have hsum : (m + 1) * onesRect M ≤ onesRect M + (m + 1) * u := by
    calc (m + 1) * onesRect M
        = ∑ _r₀ : Fin (m + 1), onesRect M := by simp
      _ ≤ ∑ r₀ : Fin (m + 1), (rowDeg M r₀ + u) := Finset.sum_le_sum fun r₀ _ => hrow r₀
      _ = (∑ r₀ : Fin (m + 1), rowDeg M r₀) + ∑ _r₀ : Fin (m + 1), u := Finset.sum_add_distrib
      _ = onesRect M + (m + 1) * u := by rw [sum_rowDeg_eq_onesRect]; simp
  have hmul : onesRect M * m ≤ (m + 1) * u := by
    have hstep : (m + 1) * onesRect M = m * onesRect M + onesRect M := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm (onesRect M) m]
    omega
  exact (Nat.le_div_iff_mul_le hm).mpr hmul

private theorem upperBoundAsym_iterRowDel : ∀ {m n s t steps u : ℕ}, 1 ≤ m →
    UpperBoundAsym m n s t u → UpperBoundAsym (m + steps) n s t (iterRowDel m steps u)
  | _, _, _, _, 0, _, _, h => h
  | m, n, s, t, steps + 1, u, hm, h => by
    rw [show m + (steps + 1) = (m + 1) + steps by omega]
    exact upperBoundAsym_iterRowDel (by omega) (upperBoundAsym_row_del hm h)

private theorem upperBoundAsym_iterColDel {m n s t steps u : ℕ} (hn : 1 ≤ n)
    (h : UpperBoundAsym m n s t u) :
    UpperBoundAsym m (n + steps) s t (iterRowDel n steps u) :=
  upperBoundAsym_transpose (upperBoundAsym_iterRowDel hn (upperBoundAsym_transpose h))

private theorem sum_colDeg_mul_pred_le {m n s t : ℕ} (hs : 2 ≤ s)
    (L : ℕ → ℕ) (hL : ∀ r : ℕ, r ≤ n → UpperBoundAsym (m - 1) r (s - 1) t (L r))
    {M : Fin m → Fin n → Bool} (hfree : ¬ HasAllOnesAsym s t M) :
    ∑ c : Fin n, colDeg M c * (colDeg M c - 1) ≤ ∑ r : Fin m, L (rowDeg M r) := by
  rcases m with _ | m'
  · have hcol0 : ∀ c : Fin n, colDeg M c = 0 := by
      intro c
      simp [colDeg]
    simp [hcol0]
  · have hsub : ∀ r₀ : Fin (m' + 1),
        ∑ c : Fin n, (if M r₀ c = true then
            ∑ i : Fin m', (if M (r₀.succAbove i) c = true then 1 else 0) else 0) ≤
          L (rowDeg M r₀) := by
      intro r₀
      let Nr₀ : Finset (Fin n) := Finset.univ.filter fun c : Fin n => M r₀ c = true
      let k : ℕ := Fintype.card Nr₀
      have hk : k = rowDeg M r₀ := by
        dsimp [k]
        rw [Fintype.card_coe]
        rfl
      let e : Fin k ≃ Nr₀ := (Fintype.equivFin Nr₀).symm
      let Mr₀ : Fin m' → Fin k → Bool := fun i j => M (r₀.succAbove i) (e j).1
      have hfree' : ¬ HasAllOnesAsym (s - 1) t Mr₀ := by
        rintro ⟨rows', cols', hrc', hcc', hall⟩
        let rows : Finset (Fin (m' + 1)) := {r₀} ∪ rows'.image r₀.succAbove
        have hdisj : Disjoint ({r₀} : Finset (Fin (m' + 1))) (rows'.image r₀.succAbove) := by
          rw [Finset.disjoint_singleton_left]
          intro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          exact Fin.succAbove_ne r₀ i hi
        have hrc : rows.card = s := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
            Finset.card_image_of_injective _ (@Fin.succAbove_right_injective _ r₀), hrc']
          omega
        let cols : Finset (Fin n) := cols'.image (fun j => (e j).1)
        have hinj : Function.Injective (fun j : Fin k => (e j).1) :=
          fun j₁ j₂ h => e.injective (Subtype.ext h)
        have hcc : cols.card = t := by
          rw [Finset.card_image_of_injective _ hinj, hcc']
        refine hfree ⟨rows, cols, hrc, hcc, fun r hr c hc => ?_⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        rcases Finset.mem_union.mp hr with hr0 | hr'
        · rw [Finset.mem_singleton.mp hr0]
          exact (Finset.mem_filter.mp (e j).2).2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr'
          exact hall i hi j hj
      have hbound : onesRect Mr₀ ≤ L (rowDeg M r₀) := by
        have hL' : UpperBoundAsym m' k (s - 1) t (L (rowDeg M r₀)) := by
          rw [hk]
          exact hL (rowDeg M r₀) (rowDeg_le M r₀)
        exact hL' Mr₀ hfree'
      have heq :
          onesRect Mr₀ = ∑ c : Fin n, (if M r₀ c = true then
              ∑ i : Fin m', (if M (r₀.succAbove i) c = true then 1 else 0) else 0) := by
        have hrow_eq : ∀ i : Fin m',
            rowDeg Mr₀ i =
              ∑ c : Fin n, (if M r₀ c = true then
                  if M (r₀.succAbove i) c = true then 1 else 0 else 0) := by
          intro i
          have hcard :
              rowDeg Mr₀ i = (Nr₀.filter fun c => M (r₀.succAbove i) c = true).card := by
            refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_filter.mpr ⟨(e j).2, (Finset.mem_filter.mp hj).2⟩
            · intro j₁ _ j₂ _ h
              exact e.injective (Subtype.ext h)
            · intro c hc
              have hc' := Finset.mem_filter.mp hc
              refine ⟨e.symm ⟨c, hc'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · change M (r₀.succAbove i) (e (e.symm ⟨c, hc'.1⟩)).1 = true
                rw [e.apply_symm_apply]
                exact hc'.2
              · rw [e.apply_symm_apply]
          rw [hcard, Finset.card_filter,
            show Nr₀ = Finset.univ.filter (fun c : Fin n => M r₀ c = true) from rfl,
            Finset.sum_filter]
        rw [← sum_rowDeg_eq_onesRect Mr₀]
        calc ∑ i : Fin m', rowDeg Mr₀ i
            = ∑ i : Fin m', ∑ c : Fin n, (if M r₀ c = true then
                if M (r₀.succAbove i) c = true then 1 else 0 else 0) :=
                  Finset.sum_congr rfl fun i _ => hrow_eq i
          _ = ∑ c : Fin n, ∑ i : Fin m', (if M r₀ c = true then
                if M (r₀.succAbove i) c = true then 1 else 0 else 0) := Finset.sum_comm
          _ = ∑ c : Fin n, (if M r₀ c = true then
                ∑ i : Fin m', (if M (r₀.succAbove i) c = true then 1 else 0) else 0) := by
                  refine Finset.sum_congr rfl fun c _ => ?_
                  split_ifs <;> simp
      rw [← heq]
      exact hbound
    have hsum_rows :
        ∑ r₀ : Fin (m' + 1), ∑ c : Fin n, (if M r₀ c = true then
            ∑ i : Fin m', (if M (r₀.succAbove i) c = true then 1 else 0) else 0) ≤
          ∑ r₀ : Fin (m' + 1), L (rowDeg M r₀) :=
      Finset.sum_le_sum fun r₀ _ => hsub r₀
    rw [Finset.sum_comm] at hsum_rows
    have hlhs_eq :
        ∑ c : Fin n, ∑ r₀ : Fin (m' + 1), (if M r₀ c = true then
            ∑ i : Fin m', (if M (r₀.succAbove i) c = true then 1 else 0) else 0) =
          ∑ c : Fin n, colDeg M c * (colDeg M c - 1) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hterm : ∀ r₀ : Fin (m' + 1),
          (if M r₀ c = true then
              ∑ i : Fin m', (if M (r₀.succAbove i) c = true then 1 else 0) else 0) =
            (if M r₀ c = true then colDeg M c - 1 else 0) := by
        intro r₀
        split_ifs with hc
        · have hpart : colDeg M c =
              (if M r₀ c = true then 1 else 0) +
                ∑ i : Fin m', (if M (r₀.succAbove i) c = true then 1 else 0) := by
            have hcol : colDeg M c = ∑ r : Fin (m' + 1), (if M r c = true then 1 else 0) := by
              rw [colDeg, Finset.card_filter]
            rw [hcol]
            exact Fin.sum_univ_succAbove (fun r : Fin (m' + 1) => if M r c = true then 1 else 0) r₀
          simp only [hc, ↓reduceIte] at hpart
          omega
        · rfl
      calc ∑ r₀ : Fin (m' + 1), (if M r₀ c = true then
              ∑ i : Fin m', (if M (r₀.succAbove i) c = true then 1 else 0) else 0)
          = ∑ r₀ : Fin (m' + 1), (if M r₀ c = true then colDeg M c - 1 else 0) :=
              Finset.sum_congr rfl fun r₀ _ => hterm r₀
        _ = ∑ _r₀ ∈ Finset.univ.filter (fun r : Fin (m' + 1) => M r c = true),
              (colDeg M c - 1) := by rw [← Finset.sum_filter]
        _ = colDeg M c * (colDeg M c - 1) := by
              rw [Finset.sum_const, smul_eq_mul]
              rfl
    rw [← hlhs_eq]
    exact hsum_rows

private theorem sum_rowDeg_mul_pred_le {m n s t : ℕ} (ht : 2 ≤ t)
    (L : ℕ → ℕ) (hL : ∀ c : ℕ, c ≤ m → UpperBoundAsym (n - 1) c (t - 1) s (L c))
    {M : Fin m → Fin n → Bool} (hfree : ¬ HasAllOnesAsym s t M) :
    ∑ r : Fin m, rowDeg M r * (rowDeg M r - 1) ≤ ∑ c : Fin n, L (colDeg M c) := by
  have hfreeT : ¬ HasAllOnesAsym t s (fun c r => M r c) := by
    rintro ⟨cols, rows, hc, hr, hall⟩
    exact hfree ⟨rows, cols, hr, hc, fun r hr' c hc' => hall c hc' r hr'⟩
  exact sum_colDeg_mul_pred_le ht L hL hfreeT

private theorem nat_mul_pred_cast (d : ℕ) :
    ((d * (d - 1) : ℕ) : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
  cases d with
  | zero => simp
  | succ k => simp [Nat.cast_mul]

private theorem upperBoundAsym_neighSq {n t u : ℕ} (ht : 2 ≤ t)
    (L : ℕ → ℕ) (hL : ∀ d : ℕ, d ≤ n → UpperBoundAsym (n - 1) d (t - 1) t (L d))
    (lam_deg lam_n mu_load mu_base : ℤ)
    (hld : 0 ≤ lam_deg) (hml : 0 ≤ mu_load) (hmb : 0 ≤ mu_base)
    (hdeg : ∀ d : ℕ, d ≤ n →
      lam_deg * (d : ℤ) + lam_n ≤
        mu_load * ((d : ℤ) * ((d : ℤ) - 1) - (L d : ℤ)) + mu_base * (fastChoose d t : ℤ))
    (hrhs : mu_base * (((t - 1 : ℕ) * fastChoose n t : ℕ) : ℤ) <
      lam_deg * ((u + 1 : ℕ) : ℤ) + lam_n * (n : ℤ)) :
    UpperBoundAsym n n t t u := by
  intro M hfree
  by_contra hlt
  have hU : ((u + 1 : ℕ) : ℤ) ≤ (onesRect M : ℤ) := by omega
  have hloadC := sum_colDeg_mul_pred_le ht L hL hfree
  have hloadR := sum_rowDeg_mul_pred_le ht L hL hfree
  have hloadZ :
      (∑ c : Fin n, ((colDeg M c : ℤ) * ((colDeg M c : ℤ) - 1) - (L (colDeg M c) : ℤ))) +
        (∑ r : Fin n, ((rowDeg M r : ℤ) * ((rowDeg M r : ℤ) - 1) - (L (rowDeg M r) : ℤ))) ≤ 0 := by
    have hC : (∑ c : Fin n, (colDeg M c : ℤ) * ((colDeg M c : ℤ) - 1)) ≤
        ∑ r : Fin n, (L (rowDeg M r) : ℤ) := by
      have hc' : (∑ c : Fin n, ((colDeg M c * (colDeg M c - 1) : ℕ) : ℤ)) ≤
          ∑ r : Fin n, (L (rowDeg M r) : ℤ) := by
        exact_mod_cast hloadC
      simpa only [nat_mul_pred_cast] using hc'
    have hR : (∑ r : Fin n, (rowDeg M r : ℤ) * ((rowDeg M r : ℤ) - 1)) ≤
        ∑ c : Fin n, (L (colDeg M c) : ℤ) := by
      have hr' : (∑ r : Fin n, ((rowDeg M r * (rowDeg M r - 1) : ℕ) : ℤ)) ≤
          ∑ c : Fin n, (L (colDeg M c) : ℤ) := by
        exact_mod_cast hloadR
      simpa only [nat_mul_pred_cast] using hr'
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    omega
  have hbaseC : (∑ c : Fin n, (fastChoose (colDeg M c) t : ℤ)) ≤
      (((t - 1 : ℕ) * fastChoose n t : ℕ) : ℤ) := by
    have h := sum_choose_colDeg_asym_le (by omega : 1 ≤ t) hfree
    simp only [fastChoose_eq]
    exact_mod_cast h
  have hbaseR : (∑ r : Fin n, (fastChoose (rowDeg M r) t : ℤ)) ≤
      (((t - 1 : ℕ) * fastChoose n t : ℕ) : ℤ) := by
    have h := sum_choose_rowDeg_asym_le (by omega : 1 ≤ t) hfree
    simp only [fastChoose_eq]
    exact_mod_cast h
  have hsumC :
      lam_deg * (onesRect M : ℤ) + lam_n * (n : ℤ) ≤
        mu_load * (∑ c : Fin n, ((colDeg M c : ℤ) * ((colDeg M c : ℤ) - 1) - (L (colDeg M c) : ℤ))) +
          mu_base * (∑ c : Fin n, (fastChoose (colDeg M c) t : ℤ)) := by
    calc lam_deg * (onesRect M : ℤ) + lam_n * (n : ℤ)
        = ∑ c : Fin n, (lam_deg * (colDeg M c : ℤ) + lam_n) := by
            have h1 : (onesRect M : ℤ) = ∑ c : Fin n, (colDeg M c : ℤ) := by
              rw [← sum_colDeg_eq_onesRect M, Nat.cast_sum]
            have h2 : (n : ℤ) = ∑ _c : Fin n, (1 : ℤ) := by simp
            rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => by rw [Int.mul_one]
      _ ≤ ∑ c : Fin n,
            (mu_load * ((colDeg M c : ℤ) * ((colDeg M c : ℤ) - 1) - (L (colDeg M c) : ℤ)) +
              mu_base * (fastChoose (colDeg M c) t : ℤ)) :=
            Finset.sum_le_sum fun c _ => hdeg (colDeg M c) (colDeg_le M c)
      _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsumR :
      lam_deg * (onesRect M : ℤ) + lam_n * (n : ℤ) ≤
        mu_load * (∑ r : Fin n, ((rowDeg M r : ℤ) * ((rowDeg M r : ℤ) - 1) - (L (rowDeg M r) : ℤ))) +
          mu_base * (∑ r : Fin n, (fastChoose (rowDeg M r) t : ℤ)) := by
    calc lam_deg * (onesRect M : ℤ) + lam_n * (n : ℤ)
        = ∑ r : Fin n, (lam_deg * (rowDeg M r : ℤ) + lam_n) := by
            have h1 : (onesRect M : ℤ) = ∑ r : Fin n, (rowDeg M r : ℤ) := by
              rw [← sum_rowDeg_eq_onesRect M, Nat.cast_sum]
            have h2 : (n : ℤ) = ∑ _r : Fin n, (1 : ℤ) := by simp
            rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by rw [Int.mul_one]
      _ ≤ ∑ r : Fin n,
            (mu_load * ((rowDeg M r : ℤ) * ((rowDeg M r : ℤ) - 1) - (L (rowDeg M r) : ℤ)) +
              mu_base * (fastChoose (rowDeg M r) t : ℤ)) :=
            Finset.sum_le_sum fun r _ => hdeg (rowDeg M r) (rowDeg_le M r)
      _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hml_nonpos :
      mu_load * ((∑ c : Fin n, ((colDeg M c : ℤ) * ((colDeg M c : ℤ) - 1) - (L (colDeg M c) : ℤ))) +
        (∑ r : Fin n, ((rowDeg M r : ℤ) * ((rowDeg M r : ℤ) - 1) - (L (rowDeg M r) : ℤ)))) ≤ 0 := by
    simpa [Int.mul_zero] using Int.mul_le_mul_of_nonneg_left hloadZ hml
  have hmb_sum :
      mu_base * ((∑ c : Fin n, (fastChoose (colDeg M c) t : ℤ)) +
        ∑ r : Fin n, (fastChoose (rowDeg M r) t : ℤ)) ≤
        mu_base * (2 * (((t - 1 : ℕ) * fastChoose n t : ℕ) : ℤ)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hmb
  have hU_mul : lam_deg * ((u + 1 : ℕ) : ℤ) ≤ lam_deg * (onesRect M : ℤ) :=
    Int.mul_le_mul_of_nonneg_left hU hld
  rw [Int.mul_add] at hml_nonpos hmb_sum
  rw [← Int.mul_assoc, Int.mul_comm mu_base 2, Int.mul_assoc] at hmb_sum
  omega

private theorem upperBoundAsym_neighRect {m n s t u : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (Lr : ℕ → ℕ) (hLr : ∀ r : ℕ, r ≤ n → UpperBoundAsym (m - 1) r (s - 1) t (Lr r))
    (Lc : ℕ → ℕ) (hLc : ∀ c : ℕ, c ≤ m → UpperBoundAsym (n - 1) c (t - 1) s (Lc c))
    (lam_wr lam_wc lam_m lam_n mu_lr mu_lc mu_br mu_bc : ℤ)
    (hlw : 0 ≤ lam_wr + lam_wc) (hmlr : 0 ≤ mu_lr) (hmlc : 0 ≤ mu_lc)
    (hmbr : 0 ≤ mu_br) (hmbc : 0 ≤ mu_bc)
    (hrow : ∀ r : ℕ, r ≤ n →
      lam_wr * (r : ℤ) + lam_m ≤
        mu_lc * ((r : ℤ) * ((r : ℤ) - 1)) - mu_lr * (Lr r : ℤ) + mu_br * (fastChoose r t : ℤ))
    (hcol : ∀ c : ℕ, c ≤ m →
      lam_wc * (c : ℤ) + lam_n ≤
        mu_lr * ((c : ℤ) * ((c : ℤ) - 1)) - mu_lc * (Lc c : ℤ) + mu_bc * (fastChoose c s : ℤ))
    (hrhs :
      mu_br * (((s - 1 : ℕ) * fastChoose n t : ℕ) : ℤ) +
        mu_bc * (((t - 1 : ℕ) * fastChoose m s : ℕ) : ℤ) <
        (lam_wr + lam_wc) * ((u + 1 : ℕ) : ℤ) + lam_m * (m : ℤ) + lam_n * (n : ℤ)) :
    UpperBoundAsym m n s t u := by
  intro M hfree
  by_contra hlt
  have hU : ((u + 1 : ℕ) : ℤ) ≤ (onesRect M : ℤ) := by omega
  have hloadC := sum_colDeg_mul_pred_le hs Lr hLr hfree
  have hloadR := sum_rowDeg_mul_pred_le ht Lc hLc hfree
  have hC : (∑ c : Fin n, (colDeg M c : ℤ) * ((colDeg M c : ℤ) - 1)) -
      ∑ r : Fin m, (Lr (rowDeg M r) : ℤ) ≤ 0 := by
    have hc' : (∑ c : Fin n, ((colDeg M c * (colDeg M c - 1) : ℕ) : ℤ)) ≤
        ∑ r : Fin m, (Lr (rowDeg M r) : ℤ) := by
      exact_mod_cast hloadC
    simp only [nat_mul_pred_cast] at hc'
    omega
  have hR : (∑ r : Fin m, (rowDeg M r : ℤ) * ((rowDeg M r : ℤ) - 1)) -
      ∑ c : Fin n, (Lc (colDeg M c) : ℤ) ≤ 0 := by
    have hr' : (∑ r : Fin m, ((rowDeg M r * (rowDeg M r - 1) : ℕ) : ℤ)) ≤
        ∑ c : Fin n, (Lc (colDeg M c) : ℤ) := by
      exact_mod_cast hloadR
    simp only [nat_mul_pred_cast] at hr'
    omega
  have hbaseR : (∑ r : Fin m, (fastChoose (rowDeg M r) t : ℤ)) ≤
      (((s - 1 : ℕ) * fastChoose n t : ℕ) : ℤ) := by
    have h := sum_choose_rowDeg_asym_le (by omega : 1 ≤ s) hfree
    simp only [fastChoose_eq]
    exact_mod_cast h
  have hbaseC : (∑ c : Fin n, (fastChoose (colDeg M c) s : ℤ)) ≤
      (((t - 1 : ℕ) * fastChoose m s : ℕ) : ℤ) := by
    have h := sum_choose_colDeg_asym_le (by omega : 1 ≤ t) hfree
    simp only [fastChoose_eq]
    exact_mod_cast h
  have hsumR :
      lam_wr * (onesRect M : ℤ) + lam_m * (m : ℤ) ≤
        mu_lc * (∑ r : Fin m, (rowDeg M r : ℤ) * ((rowDeg M r : ℤ) - 1)) -
          mu_lr * (∑ r : Fin m, (Lr (rowDeg M r) : ℤ)) +
          mu_br * (∑ r : Fin m, (fastChoose (rowDeg M r) t : ℤ)) := by
    calc lam_wr * (onesRect M : ℤ) + lam_m * (m : ℤ)
        = ∑ r : Fin m, (lam_wr * (rowDeg M r : ℤ) + lam_m) := by
            have h1 : (onesRect M : ℤ) = ∑ r : Fin m, (rowDeg M r : ℤ) := by
              rw [← sum_rowDeg_eq_onesRect M, Nat.cast_sum]
            have h2 : (m : ℤ) = ∑ _r : Fin m, (1 : ℤ) := by simp
            rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by rw [Int.mul_one]
      _ ≤ ∑ r : Fin m,
            (mu_lc * ((rowDeg M r : ℤ) * ((rowDeg M r : ℤ) - 1)) -
              mu_lr * (Lr (rowDeg M r) : ℤ) + mu_br * (fastChoose (rowDeg M r) t : ℤ)) :=
            Finset.sum_le_sum fun r _ => hrow (rowDeg M r) (rowDeg_le M r)
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsumC :
      lam_wc * (onesRect M : ℤ) + lam_n * (n : ℤ) ≤
        mu_lr * (∑ c : Fin n, (colDeg M c : ℤ) * ((colDeg M c : ℤ) - 1)) -
          mu_lc * (∑ c : Fin n, (Lc (colDeg M c) : ℤ)) +
          mu_bc * (∑ c : Fin n, (fastChoose (colDeg M c) s : ℤ)) := by
    calc lam_wc * (onesRect M : ℤ) + lam_n * (n : ℤ)
        = ∑ c : Fin n, (lam_wc * (colDeg M c : ℤ) + lam_n) := by
            have h1 : (onesRect M : ℤ) = ∑ c : Fin n, (colDeg M c : ℤ) := by
              rw [← sum_colDeg_eq_onesRect M, Nat.cast_sum]
            have h2 : (n : ℤ) = ∑ _c : Fin n, (1 : ℤ) := by simp
            rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => by rw [Int.mul_one]
      _ ≤ ∑ c : Fin n,
            (mu_lr * ((colDeg M c : ℤ) * ((colDeg M c : ℤ) - 1)) -
              mu_lc * (Lc (colDeg M c) : ℤ) + mu_bc * (fastChoose (colDeg M c) s : ℤ)) :=
            Finset.sum_le_sum fun c _ => hcol (colDeg M c) (colDeg_le M c)
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmC :
      mu_lr * ((∑ c : Fin n, (colDeg M c : ℤ) * ((colDeg M c : ℤ) - 1)) -
        ∑ r : Fin m, (Lr (rowDeg M r) : ℤ)) ≤ 0 := by
    simpa [Int.mul_zero] using Int.mul_le_mul_of_nonneg_left hC hmlr
  have hmR :
      mu_lc * ((∑ r : Fin m, (rowDeg M r : ℤ) * ((rowDeg M r : ℤ) - 1)) -
        ∑ c : Fin n, (Lc (colDeg M c) : ℤ)) ≤ 0 := by
    simpa [Int.mul_zero] using Int.mul_le_mul_of_nonneg_left hR hmlc
  have hmBR := Int.mul_le_mul_of_nonneg_left hbaseR hmbr
  have hmBC := Int.mul_le_mul_of_nonneg_left hbaseC hmbc
  have hU_mul : (lam_wr + lam_wc) * ((u + 1 : ℕ) : ℤ) ≤ (lam_wr + lam_wc) * (onesRect M : ℤ) :=
    Int.mul_le_mul_of_nonneg_left hU hlw
  rw [Int.mul_sub] at hmC hmR
  simp only [Int.add_mul] at hU_mul hrhs
  omega

private inductive AsymStep : Type
  | dgh22 (lam_deg lam_n : ℤ) (items : List (ℤ × ColCon))
  | dgh22T (lam_deg lam_n : ℤ) (items : List (ℤ × ColCon))
  | rowDelRoman (bm steps : ℕ)
  | colDelRoman (bn steps : ℕ)
  | rowDel (steps idx : ℕ)
  | colDel (steps idx : ℕ)
  | neighSq (lam_deg lam_n mu_load mu_base : ℤ) (ov : List (ℕ × ℕ))
  | neighRect (lam_wr lam_wc lam_m lam_n mu_lr mu_lc mu_br mu_bc : ℤ)
      (ovR ovC : List (ℕ × ℕ))

private structure AsymEntry where
  m : ℕ
  n : ℕ
  s : ℕ
  t : ℕ
  u : ℕ
  step : AsymStep

private def ValidEntry (e : AsymEntry) : Prop :=
  UpperBoundAsym e.m e.n e.s e.t e.u

private def lookupOv (rest : List AsymEntry) (ov : List (ℕ × ℕ)) (m s t d : ℕ) : ℕ :=
  match ov.find? (fun p => p.1 == d) with
  | some (_, idx) =>
      match rest[idx]? with
      | some e =>
          if (e.m = m ∧ e.n = d ∧ e.s = s ∧ e.t = t) ∨
             (e.n = m ∧ e.m = d ∧ e.t = s ∧ e.s = t)
          then e.u
          else romanBestAsym m d s t
      | none => romanBestAsym m d s t
  | none => romanBestAsym m d s t

private theorem lookupOv_sound {rest : List AsymEntry} (hrest : ∀ e ∈ rest, ValidEntry e)
    (ov : List (ℕ × ℕ)) (m s t d : ℕ) :
    UpperBoundAsym m d s t (lookupOv rest ov m s t d) := by
  dsimp [lookupOv]
  cases hfind : ov.find? (fun p => p.1 == d) with
  | none => exact upperBoundAsym_romanBest m d s t
  | some val =>
      rcases val with ⟨fst, idx⟩
      dsimp only
      cases hget : rest[idx]? with
      | none => exact upperBoundAsym_romanBest m d s t
      | some e =>
          dsimp only
          split_ifs with hmatch
          · have he := hrest e (List.mem_of_getElem? hget)
            rcases hmatch with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · rw [← h1, ← h2, ← h3, ← h4]
              exact he
            · refine upperBoundAsym_transpose ?_
              rw [← h1, ← h2, ← h3, ← h4]
              exact he
          · exact upperBoundAsym_romanBest m d s t

private def checkAllRange (hi : ℕ) (p : ℕ → Bool) : Bool :=
  match hi with
  | 0 => p 0
  | d + 1 => p (d + 1) && checkAllRange d p

private theorem forall_of_checkAllRange (p : ℕ → Bool) :
    ∀ k : ℕ, checkAllRange k p = true → ∀ d : ℕ, d ≤ k → p d = true
  | 0, h, d, hd => by
      have hd0 : d = 0 := by omega
      subst hd0
      simpa [checkAllRange] using h
  | k + 1, h, d, hd => by
      simp only [checkAllRange, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hd with rfl | hlt
      · exact h.1
      · exact forall_of_checkAllRange p k h.2 d (by omega)

private def checkStep (rest : List AsymEntry) (e : AsymEntry) : Bool :=
  match e.step with
  | .dgh22 lam_deg lam_n items =>
      decide (e.s = 2 ∧ e.t = 2) && checkLPCert e.m e.n 2 (e.u + 1) lam_deg lam_n items
  | .dgh22T lam_deg lam_n items =>
      decide (e.s = 2 ∧ e.t = 2) && checkLPCert e.n e.m 2 (e.u + 1) lam_deg lam_n items
  | .rowDelRoman bm steps =>
      decide (bm + steps = e.m ∧ 1 ≤ bm ∧ iterRowDel bm steps (romanBestAsym bm e.n e.s e.t) = e.u)
  | .colDelRoman bn steps =>
      decide (bn + steps = e.n ∧ 1 ≤ bn ∧ iterRowDel bn steps (romanBestAsym e.m bn e.s e.t) = e.u)
  | .rowDel steps idx =>
      match rest[idx]? with
      | none => false
      | some b =>
          decide (b.m + steps = e.m ∧ b.n = e.n ∧ b.s = e.s ∧ b.t = e.t ∧ 1 ≤ b.m ∧
            iterRowDel b.m steps b.u = e.u) ||
          decide (b.n + steps = e.m ∧ b.m = e.n ∧ b.t = e.s ∧ b.s = e.t ∧ 1 ≤ b.n ∧
            iterRowDel b.n steps b.u = e.u)
  | .colDel steps idx =>
      match rest[idx]? with
      | none => false
      | some b =>
          decide (b.m = e.m ∧ b.n + steps = e.n ∧ b.s = e.s ∧ b.t = e.t ∧ 1 ≤ b.n ∧
            iterRowDel b.n steps b.u = e.u) ||
          decide (b.n = e.m ∧ b.m + steps = e.n ∧ b.t = e.s ∧ b.s = e.t ∧ 1 ≤ b.m ∧
            iterRowDel b.m steps b.u = e.u)
  | .neighSq lam_deg lam_n mu_load mu_base ov =>
      decide (e.m = e.n ∧ e.s = e.t ∧ 2 ≤ e.t ∧ 0 ≤ lam_deg ∧ 0 ≤ mu_load ∧ 0 ≤ mu_base) &&
      checkAllRange e.n (fun d =>
        decide (lam_deg * (d : ℤ) + lam_n ≤
          mu_load * ((d : ℤ) * ((d : ℤ) - 1) - (lookupOv rest ov (e.m - 1) (e.s - 1) e.t d : ℤ)) +
            mu_base * (fastChoose d e.t : ℤ))) &&
      decide (mu_base * (((e.t - 1 : ℕ) * fastChoose e.n e.t : ℕ) : ℤ) <
        lam_deg * ((e.u + 1 : ℕ) : ℤ) + lam_n * (e.n : ℤ))
  | .neighRect lam_wr lam_wc lam_m lam_n mu_lr mu_lc mu_br mu_bc ovR ovC =>
      decide (2 ≤ e.s ∧ 2 ≤ e.t ∧ 0 ≤ lam_wr + lam_wc ∧
        0 ≤ mu_lr ∧ 0 ≤ mu_lc ∧ 0 ≤ mu_br ∧ 0 ≤ mu_bc) &&
      checkAllRange e.n (fun r =>
        decide (lam_wr * (r : ℤ) + lam_m ≤
          mu_lc * ((r : ℤ) * ((r : ℤ) - 1)) -
            mu_lr * (lookupOv rest ovR (e.m - 1) (e.s - 1) e.t r : ℤ) +
            mu_br * (fastChoose r e.t : ℤ))) &&
      checkAllRange e.m (fun c =>
        decide (lam_wc * (c : ℤ) + lam_n ≤
          mu_lr * ((c : ℤ) * ((c : ℤ) - 1)) -
            mu_lc * (lookupOv rest ovC (e.n - 1) (e.t - 1) e.s c : ℤ) +
            mu_bc * (fastChoose c e.s : ℤ))) &&
      decide (mu_br * (((e.s - 1 : ℕ) * fastChoose e.n e.t : ℕ) : ℤ) +
          mu_bc * (((e.t - 1 : ℕ) * fastChoose e.m e.s : ℕ) : ℤ) <
        (lam_wr + lam_wc) * ((e.u + 1 : ℕ) : ℤ) + lam_m * (e.m : ℤ) + lam_n * (e.n : ℤ))

private theorem checkStep_sound {rest : List AsymEntry} (hrest : ∀ e ∈ rest, ValidEntry e)
    {e : AsymEntry} (h : checkStep rest e = true) : ValidEntry e := by
  dsimp [ValidEntry]
  cases hstep : e.step with
  | dgh22 lam_deg lam_n items =>
      simp only [checkStep, hstep, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hs, ht⟩, hlp⟩
      rw [hs, ht]
      exact upperBoundAsym_of_dgh22 (upperBoundRect_of_checkLPCert rfl lam_deg lam_n items hlp)
  | dgh22T lam_deg lam_n items =>
      simp only [checkStep, hstep, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hs, ht⟩, hlp⟩
      rw [hs, ht]
      exact upperBoundAsym_transpose
        (upperBoundAsym_of_dgh22 (upperBoundRect_of_checkLPCert rfl lam_deg lam_n items hlp))
  | rowDelRoman bm steps =>
      simp only [checkStep, hstep, decide_eq_true_eq] at h
      rcases h with ⟨hadd, hm, hu⟩
      rw [← hadd, ← hu]
      exact upperBoundAsym_iterRowDel hm (upperBoundAsym_romanBest bm e.n e.s e.t)
  | colDelRoman bn steps =>
      simp only [checkStep, hstep, decide_eq_true_eq] at h
      rcases h with ⟨hadd, hn, hu⟩
      rw [← hadd, ← hu]
      exact upperBoundAsym_iterColDel hn (upperBoundAsym_romanBest e.m bn e.s e.t)
  | rowDel steps idx =>
      simp only [checkStep, hstep] at h
      cases hget : rest[idx]? with
      | none => simp [hget] at h
      | some b =>
          rw [hget] at h
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h
          have hb := hrest b (List.mem_of_getElem? hget)
          rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
          · rw [← h1, ← h2, ← h3, ← h4, ← h6]
            exact upperBoundAsym_iterRowDel h5 hb
          · rw [← h1, ← h2, ← h3, ← h4, ← h6]
            exact upperBoundAsym_iterRowDel h5 (upperBoundAsym_transpose hb)
  | colDel steps idx =>
      simp only [checkStep, hstep] at h
      cases hget : rest[idx]? with
      | none => simp [hget] at h
      | some b =>
          rw [hget] at h
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h
          have hb := hrest b (List.mem_of_getElem? hget)
          rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
          · rw [← h1, ← h2, ← h3, ← h4, ← h6]
            exact upperBoundAsym_iterColDel h5 hb
          · rw [← h1, ← h2, ← h3, ← h4, ← h6]
            exact upperBoundAsym_iterColDel h5 (upperBoundAsym_transpose hb)
  | neighSq lam_deg lam_n mu_load mu_base ov =>
      simp only [checkStep, hstep, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hm, hs, ht, hld, hml, hmb⟩, hdeg⟩, hrhs⟩
      have hdeg' := forall_of_checkAllRange _ e.n hdeg
      have hdeg'' : ∀ d : ℕ, d ≤ e.n →
          lam_deg * (d : ℤ) + lam_n ≤
            mu_load * ((d : ℤ) * ((d : ℤ) - 1) - (lookupOv rest ov (e.m - 1) (e.s - 1) e.t d : ℤ)) +
              mu_base * (fastChoose d e.t : ℤ) :=
        fun d hd => of_decide_eq_true (hdeg' d hd)
      have hL : ∀ d : ℕ, d ≤ e.n →
          UpperBoundAsym (e.n - 1) d (e.t - 1) e.t (lookupOv rest ov (e.m - 1) (e.s - 1) e.t d) := by
        intro d _
        have hcongr : ∀ {m₁ m₂ s₁ s₂ u_v : ℕ}, m₁ = m₂ → s₁ = s₂ →
            UpperBoundAsym m₁ d s₁ e.t u_v → UpperBoundAsym m₂ d s₂ e.t u_v :=
          fun hm' hs' h => hm' ▸ hs' ▸ h
        exact hcongr (by omega) (by omega) (lookupOv_sound hrest ov (e.m - 1) (e.s - 1) e.t d)
      rw [hm, hs]
      exact upperBoundAsym_neighSq ht (lookupOv rest ov (e.m - 1) (e.s - 1) e.t) hL
        lam_deg lam_n mu_load mu_base hld hml hmb hdeg'' hrhs
  | neighRect lam_wr lam_wc lam_m lam_n mu_lr mu_lc mu_br mu_bc ovR ovC =>
      simp only [checkStep, hstep, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨hs, ht, hlw, hmlr, hmlc, hmbr, hmbc⟩, hrow⟩, hcol⟩, hrhs⟩
      have hrow' := forall_of_checkAllRange _ e.n hrow
      have hcol' := forall_of_checkAllRange _ e.m hcol
      exact upperBoundAsym_neighRect hs ht
        (lookupOv rest ovR (e.m - 1) (e.s - 1) e.t)
        (fun r _ => lookupOv_sound hrest ovR (e.m - 1) (e.s - 1) e.t r)
        (lookupOv rest ovC (e.n - 1) (e.t - 1) e.s)
        (fun c _ => lookupOv_sound hrest ovC (e.n - 1) (e.t - 1) e.s c)
        lam_wr lam_wc lam_m lam_n mu_lr mu_lc mu_br mu_bc
        hlw hmlr hmlc hmbr hmbc
        (fun r hr => of_decide_eq_true (hrow' r hr))
        (fun c hc => of_decide_eq_true (hcol' c hc))
        hrhs

private def checkCount : ℕ → List AsymEntry → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, e :: rest => checkStep rest e && checkCount k rest

private theorem sound_checkCount :
    ∀ k L, checkCount k L = true →
      (∀ e ∈ L.drop k, ValidEntry e) → ∀ e ∈ L, ValidEntry e
  | 0, _, _, hdrop, _, hx => hdrop _ hx
  | _ + 1, [], _, _, _, he => by simp at he
  | k + 1, _ :: rest, h, hdrop, x, hx => by
      simp only [checkCount, Bool.and_eq_true] at h
      have hrest : ∀ y ∈ rest, ValidEntry y :=
        sound_checkCount k rest h.2 (by simpa [List.drop_succ_cons] using hdrop)
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact checkStep_sound hrest h.1
      · exact hrest x hx

private theorem checkChunk {L : List AsymEntry} (k s : ℕ)
    (hchk : checkCount k (L.drop s) = true)
    (hnext : ∀ e ∈ L.drop (s + k), ValidEntry e) :
    ∀ e ∈ L.drop s, ValidEntry e := by
  refine sound_checkCount k (L.drop s) hchk ?_
  simpa [List.drop_drop, Nat.add_comm] using hnext

private def asymTable : List AsymEntry := [
  { m := 18, n := 18, s := 5, t := 5, u := 238, step := .neighSq 15 (-199) 1 0 [(12, 41), (13, 40), (14, 11), (15, 0)] },
  { m := 15, n := 17, s := 5, t := 4, u := 181, step := .colDel 2 0 },
  { m := 15, n := 15, s := 4, t := 5, u := 161, step := .rowDel 3 0 },
  { m := 12, n := 15, s := 4, t := 5, u := 131, step := .neighRect (44013732) (-7214240) (-303442092) (-80681832) 787194 2251095 0 2465 [(11, 31), (12, 6)] [(8, 4), (9, 3), (10, 1), (11, 0)] },
  { m := 11, n := 14, s := 4, t := 4, u := 108, step := .rowDel 1 0 },
  { m := 10, n := 14, s := 4, t := 4, u := 99, step := .neighRect (14) (5) (-110) (-57) 1 1 0 0 [(9, 88), (10, 87), (11, 27)] [(7, 0)] },
  { m := 7, n := 13, s := 4, t := 3, u := 64, step := .neighRect (2083) (7393) (-30500) (-30846) 964 321 0 0 [] [] },
  { m := 9, n := 14, s := 4, t := 4, u := 90, step := .colDel 2 75 },
  { m := 8, n := 14, s := 4, t := 4, u := 81, step := .colDel 1 0 },
  { m := 8, n := 13, s := 4, t := 4, u := 76, step := .neighRect (11) (14) (-117) (-76) 2 1 0 0 [(9, 52), (10, 127), (11, 76)] [] },
  { m := 11, n := 12, s := 3, t := 5, u := 92, step := .rowDel 2 0 },
  { m := 9, n := 12, s := 3, t := 5, u := 76, step := .neighRect (4014) (1002) (-24780) (-13582) 246 325 0 0 [(8, 25)] [(7, 74), (8, 73)] },
  { m := 14, n := 17, s := 5, t := 4, u := 171, step := .colDel 1 0 },
  { m := 14, n := 16, s := 5, t := 4, u := 161, step := .neighRect (372169314) (-126982440) (-2233015884) (-513135666) 0 16916787 0 40553 [] [(8, 26), (9, 25), (10, 24), (11, 20), (12, 10), (13, 7), (14, 0)] },
  { m := 14, n := 15, s := 5, t := 3, u := 139, step := .colDel 1 0 },
  { m := 14, n := 14, s := 3, t := 5, u := 130, step := .rowDel 2 0 },
  { m := 12, n := 14, s := 3, t := 5, u := 112, step := .neighRect (29826) (-9806) (-149130) (-27033) 0 1657 0 107 [] [(8, 2), (9, 1), (10, 0)] },
  { m := 10, n := 13, s := 3, t := 4, u := 83, step := .rowDel 2 1 },
  { m := 9, n := 13, s := 3, t := 4, u := 75, step := .rowDel 1 0 },
  { m := 8, n := 13, s := 3, t := 4, u := 67, step := .neighRect (12) (13) (-110) (-63) 2 1 0 0 [(9, 0)] [] },
  { m := 7, n := 9, s := 2, t := 4, u := 37, step := .rowDelRoman 4 3 },
  { m := 13, n := 15, s := 5, t := 3, u := 131, step := .neighRect (39618) (20622) (-322530) (-250410) 2455 2946 0 0 [(10, 1), (11, 0)] [(8, 6), (9, 3)] },
  { m := 11, n := 12, s := 3, t := 4, u := 85, step := .rowDel 1 0 },
  { m := 10, n := 12, s := 3, t := 4, u := 78, step := .colDel 2 112 },
  { m := 12, n := 15, s := 5, t := 3, u := 122, step := .neighRect (4404) (104648) (-350448) (-613470) 8090 3099 0 0 [(9, 8), (10, 7), (11, 6), (12, 4)] [(8, 3), (9, 0)] },
  { m := 9, n := 14, s := 5, t := 2, u := 82, step := .colDel 1 0 },
  { m := 9, n := 13, s := 5, t := 2, u := 77, step := .rowDel 1 0 },
  { m := 8, n := 13, s := 5, t := 2, u := 69, step := .colDel 5 9 },
  { m := 8, n := 14, s := 5, t := 2, u := 74, step := .colDel 6 8 },
  { m := 11, n := 12, s := 4, t := 3, u := 85, step := .rowDel 1 0 },
  { m := 10, n := 12, s := 4, t := 3, u := 78, step := .colDel 2 105 },
  { m := 11, n := 11, s := 3, t := 4, u := 79, step := .rowDel 1 0 },
  { m := 10, n := 11, s := 3, t := 4, u := 72, step := .colDel 1 103 },
  { m := 9, n := 11, s := 3, t := 4, u := 66, step := .rowDel 2 52 },
  { m := 11, n := 15, s := 5, t := 3, u := 113, step := .colDel 4 0 },
  { m := 11, n := 11, s := 3, t := 5, u := 85, step := .rowDel 2 0 },
  { m := 9, n := 11, s := 3, t := 5, u := 71, step := .neighRect (15635) (10605) (-112679) (-79299) 1460 1383 0 0 [(8, 0)] [(7, 100), (8, 50)] },
  { m := 8, n := 8, s := 2, t := 5, u := 44, step := .rowDelRoman 5 3 },
  { m := 10, n := 15, s := 5, t := 3, u := 106, step := .rowDel 1 0 },
  { m := 9, n := 15, s := 5, t := 3, u := 96, step := .colDel 6 33 },
  { m := 8, n := 15, s := 5, t := 3, u := 90, step := .colDel 1 9 },
  { m := 13, n := 17, s := 5, t := 4, u := 160, step := .rowDel 1 0 },
  { m := 12, n := 17, s := 5, t := 4, u := 148, step := .colDel 4 22 },
  { m := 16, n := 16, s := 5, t := 5, u := 192, step := .neighSq 14 (-168) 1 0 [(11, 3), (12, 2), (13, 1), (14, 0)] },
  { m := 14, n := 15, s := 5, t := 4, u := 152, step := .rowDel 1 0 },
  { m := 13, n := 15, s := 5, t := 4, u := 142, step := .colDel 2 11 },
  { m := 12, n := 15, s := 5, t := 4, u := 132, step := .colDel 2 18 },
  { m := 11, n := 15, s := 5, t := 4, u := 123, step := .neighRect (9) (26) (-149) (-180) 2 1 0 0 [(10, 92), (11, 42), (12, 34), (13, 3)] [(8, 2), (9, 1), (10, 0)] },
  { m := 10, n := 14, s := 5, t := 3, u := 100, step := .rowDel 1 0 },
  { m := 9, n := 14, s := 5, t := 3, u := 90, step := .colDel 5 23 },
  { m := 8, n := 14, s := 5, t := 3, u := 84, step := .neighRect (11) (15) (-122) (-88) 2 1 0 0 [(10, 41), (11, 33)] [] },
  { m := 10, n := 13, s := 4, t := 4, u := 93, step := .rowDel 1 0 },
  { m := 9, n := 13, s := 4, t := 4, u := 84, step := .colDel 1 30 },
  { m := 15, n := 15, s := 5, t := 5, u := 171, step := .neighSq 29 (-332) 2 0 [(11, 16), (12, 10), (13, 2), (14, 0)] },
  { m := 14, n := 14, s := 4, t := 5, u := 143, step := .rowDel 1 0 },
  { m := 13, n := 14, s := 4, t := 5, u := 133, step := .colDel 1 1 },
  { m := 13, n := 14, s := 5, t := 4, u := 133, step := .colDel 1 0 },
  { m := 13, n := 13, s := 4, t := 5, u := 124, step := .neighRect (28) (3) (-186) (-112) 1 2 0 0 [(9, 9), (10, 8)] [(8, 2), (9, 25), (10, 24), (11, 1), (12, 0)] },
  { m := 12, n := 12, s := 4, t := 4, u := 102, step := .rowDel 3 24 },
  { m := 11, n := 12, s := 4, t := 4, u := 94, step := .rowDel 2 23 },
  { m := 8, n := 12, s := 4, t := 4, u := 72, step := .colDel 1 0 },
  { m := 8, n := 11, s := 4, t := 4, u := 66, step := .neighRect (-466) (5058) (-10110) (-20613) 470 97 0 0 [(7, 27), (8, 81), (9, 0)] [(7, 30)] },
  { m := 7, n := 9, s := 3, t := 4, u := 45, step := .rowDel 2 0 },
  { m := 5, n := 9, s := 3, t := 4, u := 33, step := .colDel 2 12 },
  { m := 12, n := 14, s := 5, t := 4, u := 124, step := .colDel 1 0 },
  { m := 12, n := 13, s := 5, t := 4, u := 116, step := .neighRect (304467856) (484151948) (-3330771220) (-3978404262) 39348393 31797542 0 223605 [(9, 3), (10, 24), (11, 2)] [(8, 13), (9, 1), (10, 0)] },
  { m := 10, n := 12, s := 5, t := 3, u := 86, step := .rowDel 1 0 },
  { m := 9, n := 12, s := 5, t := 3, u := 78, step := .colDel 3 5 },
  { m := 11, n := 11, s := 4, t := 4, u := 88, step := .rowDel 1 21 },
  { m := 9, n := 11, s := 4, t := 4, u := 73, step := .neighRect (8) (18) (-100) (-93) 2 1 0 0 [(8, 72), (9, 25), (10, 17)] [(7, 22)] },
  { m := 11, n := 14, s := 5, t := 4, u := 116, step := .neighRect (485072) (514234) (-4695992) (-4607092) 42476 36708 0 501 [(10, 69), (11, 19), (12, 11)] [(8, 7), (9, 1), (10, 0)] },
  { m := 10, n := 13, s := 5, t := 3, u := 93, step := .rowDel 1 0 },
  { m := 9, n := 13, s := 5, t := 3, u := 84, step := .colDel 4 0 },
  { m := 9, n := 9, s := 3, t := 5, u := 60, step := .rowDel 2 0 },
  { m := 7, n := 9, s := 3, t := 5, u := 48, step := .neighRect (2210) (310) (-11310) (-4620) 130 195 0 18 [(7, 2)] [(5, 0)] },
  { m := 5, n := 8, s := 3, t := 4, u := 30, step := .colDel 1 0 },
  { m := 5, n := 7, s := 3, t := 4, u := 27, step := .rowDelRoman 4 1 },
  { m := 6, n := 7, s := 2, t := 5, u := 31, step := .rowDelRoman 3 3 },
  { m := 8, n := 13, s := 5, t := 3, u := 79, step := .colDel 1 0 },
  { m := 8, n := 12, s := 5, t := 3, u := 73, step := .neighRect (25) (12) (-174) (-112) 2 2 0 0 [(9, 64)] [(7, 0)] },
  { m := 7, n := 11, s := 5, t := 2, u := 56, step := .colDel 4 0 },
  { m := 7, n := 7, s := 2, t := 5, u := 36, step := .rowDelRoman 3 4 },
  { m := 10, n := 12, s := 4, t := 4, u := 86, step := .rowDel 1 0 },
  { m := 9, n := 12, s := 4, t := 4, u := 78, step := .neighRect (-316) (3736) (-9810) (-15150) 351 68 0 0 [(7, 4), (8, 58), (9, 11), (10, 3), (11, 1)] [(7, 0)] },
  { m := 7, n := 11, s := 4, t := 3, u := 55, step := .neighRect (42) (198) (-630) (-800) 21 7 0 3 [(8, 11)] [] },
  { m := 8, n := 11, s := 3, t := 4, u := 59, step := .rowDel 1 0 },
  { m := 7, n := 11, s := 3, t := 4, u := 52, step := .colDel 1 50 },
  { m := 8, n := 10, s := 3, t := 4, u := 54, step := .rowDel 1 49 },
  { m := 7, n := 8, s := 4, t := 3, u := 42, step := .colDel 1 0 },
  { m := 7, n := 7, s := 3, t := 4, u := 37, step := .rowDelRoman 4 3 },
  { m := 10, n := 11, s := 4, t := 4, u := 80, step := .neighRect (6) (23) (-94) (-128) 2 1 0 0 [(8, 50), (9, 3), (10, 2)] [(7, 1), (8, 0)] },
  { m := 8, n := 10, s := 4, t := 3, u := 56, step := .colDel 2 50 },
  { m := 7, n := 10, s := 4, t := 3, u := 51, step := .colDel 1 51 },
  { m := 9, n := 10, s := 3, t := 4, u := 60, step := .rowDel 2 43 },
  { m := 9, n := 9, s := 3, t := 4, u := 56, step := .rowDel 1 0 },
  { m := 8, n := 9, s := 3, t := 4, u := 50, step := .neighRect (10) (6) (-59) (-38) 1 1 0 0 [(6, 1), (7, 35)] [(6, 0)] },
  { m := 6, n := 8, s := 3, t := 3, u := 32, step := .neighRect (8) (3) (-36) (-18) 1 1 0 0 [] [] },
  { m := 6, n := 7, s := 4, t := 2, u := 29, step := .colDel 1 0 },
  { m := 6, n := 6, s := 2, t := 4, u := 25, step := .rowDelRoman 3 3 },
  { m := 18, n := 18, s := 4, t := 4, u := 205, step := .neighSq 25 (-286) 2 0 [(10, 3), (11, 2), (12, 1), (13, 0)] },
  { m := 13, n := 17, s := 4, t := 3, u := 133, step := .colDel 2 5 },
  { m := 12, n := 17, s := 4, t := 3, u := 125, step := .rowDel 1 0 },
  { m := 11, n := 17, s := 4, t := 3, u := 115, step := .colDel 3 22 },
  { m := 10, n := 17, s := 4, t := 3, u := 108, step := .colDel 7 32 },
  { m := 17, n := 17, s := 4, t := 4, u := 185, step := .neighSq 13 (-142) 1 0 [(10, 11), (11, 10), (12, 9), (13, 0)] },
  { m := 13, n := 16, s := 4, t := 3, u := 126, step := .colDel 1 0 },
  { m := 13, n := 15, s := 4, t := 3, u := 119, step := .neighRect (2837) (2673) (-23290) (-23760) 297 297 0 0 [] [(7, 6), (8, 5), (9, 0)] },
  { m := 9, n := 14, s := 4, t := 2, u := 71, step := .neighRect (-6088) (19060) (-9862) (-57180) 1906 0 163 0 [(6, 3), (7, 2), (8, 1), (9, 0), (10, 90), (11, 85)] [] },
  { m := 8, n := 9, s := 3, t := 2, u := 37, step := .colDel 1 0 },
  { m := 8, n := 8, s := 2, t := 3, u := 33, step := .rowDel 2 1 },
  { m := 7, n := 8, s := 2, t := 3, u := 29, step := .rowDel 1 0 },
  { m := 6, n := 8, s := 2, t := 3, u := 25, step := .neighRect (8) (0) (-20) (-7) 0 1 0 1 [] [] },
  { m := 8, n := 14, s := 4, t := 2, u := 64, step := .colDel 5 15 },
  { m := 7, n := 14, s := 4, t := 2, u := 59, step := .colDel 7 17 },
  { m := 12, n := 16, s := 4, t := 3, u := 118, step := .rowDel 1 0 },
  { m := 11, n := 16, s := 4, t := 3, u := 109, step := .colDel 2 9 },
  { m := 10, n := 16, s := 4, t := 3, u := 102, step := .colDel 6 19 },
  { m := 16, n := 16, s := 4, t := 4, u := 167, step := .neighSq 51 (-535) 4 0 [(10, 2), (11, 1), (12, 0)] },
  { m := 12, n := 15, s := 4, t := 3, u := 111, step := .colDel 1 3 },
  { m := 11, n := 15, s := 4, t := 3, u := 103, step := .colDel 1 5 },
  { m := 10, n := 15, s := 4, t := 3, u := 96, step := .colDel 5 15 },
  { m := 15, n := 15, s := 4, t := 4, u := 150, step := .neighSq 53 (-533) 4 0 [(10, 13), (11, 3), (12, 0)] },
  { m := 12, n := 14, s := 4, t := 3, u := 104, step := .neighRect (12) (9) (-95) (-76) 1 1 0 0 [(9, 1), (10, 0)] [(7, 7), (8, 4), (9, 3)] },
  { m := 10, n := 11, s := 3, t := 3, u := 65, step := .rowDel 1 0 },
  { m := 9, n := 11, s := 3, t := 3, u := 59, step := .colDel 1 77 },
  { m := 11, n := 14, s := 4, t := 3, u := 97, step := .neighRect (12) (9) (-90) (-76) 1 1 0 0 [(8, 6), (9, 76), (10, 75)] [(7, 4), (8, 1), (9, 0)] },
  { m := 9, n := 13, s := 4, t := 2, u := 67, step := .rowDel 1 0 },
  { m := 8, n := 13, s := 4, t := 2, u := 60, step := .colDel 4 0 },
  { m := 8, n := 9, s := 4, t := 2, u := 44, step := .rowDel 1 0 },
  { m := 7, n := 9, s := 4, t := 2, u := 39, step := .colDel 2 1 },
  { m := 7, n := 13, s := 4, t := 2, u := 55, step := .colDel 6 0 },
  { m := 7, n := 7, s := 2, t := 4, u := 31, step := .rowDelRoman 4 3 },
  { m := 8, n := 10, s := 3, t := 3, u := 50, step := .rowDel 1 0 },
  { m := 7, n := 10, s := 3, t := 3, u := 44, step := .colDel 1 0 },
  { m := 7, n := 9, s := 3, t := 3, u := 40, step := .neighRect (8) (4) (-39) (-24) 1 1 0 0 [(6, 69)] [] },
  { m := 10, n := 14, s := 4, t := 3, u := 90, step := .colDel 4 0 },
  { m := 10, n := 10, s := 3, t := 4, u := 66, step := .rowDel 3 0 },
  { m := 7, n := 10, s := 3, t := 4, u := 48, step := .neighRect (11) (4) (-62) (-30) 1 1 0 0 [(7, 1), (8, 0)] [] },
  { m := 6, n := 8, s := 2, t := 4, u := 30, step := .colDel 1 0 },
  { m := 6, n := 7, s := 2, t := 4, u := 27, step := .rowDelRoman 4 2 },
  { m := 10, n := 10, s := 4, t := 4, u := 74, step := .neighSq 9 (-67) 1 0 [(7, 3), (8, 0)] },
  { m := 8, n := 9, s := 4, t := 3, u := 51, step := .colDel 1 0 },
  { m := 8, n := 8, s := 3, t := 4, u := 46, step := .rowDel 1 0 },
  { m := 7, n := 8, s := 3, t := 4, u := 41, step := .neighRect (17) (2) (-68) (-40) 1 2 0 0 [] [(6, 62), (7, 61)] },
  { m := 7, n := 9, s := 4, t := 3, u := 46, step := .neighRect (9) (5) (-50) (-34) 1 1 0 0 [(7, 61)] [] },
  { m := 30, n := 30, s := 3, t := 3, u := 356, step := .rowDel 1 0 },
  { m := 29, n := 30, s := 3, t := 3, u := 345, step := .neighRect (109) (341) (-2250) (-3014) 19 11 0 0 [(11, 10), (12, 9), (13, 8), (14, 7), (15, 3)] [(11, 2), (12, 1), (13, 0)] },
  { m := 13, n := 29, s := 3, t := 2, u := 138, step := .colDel 6 23 },
  { m := 12, n := 29, s := 3, t := 2, u := 130, step := .colDel 14 29 },
  { m := 11, n := 29, s := 3, t := 2, u := 123, step := .colDel 1 7 },
  { m := 15, n := 28, s := 3, t := 2, u := 148, step := .colDel 3 0 },
  { m := 15, n := 25, s := 3, t := 2, u := 133, step := .neighRect (-68640) (268860) (-320454) (-806580) 26886 0 3065 0 [(10, 0)] [] },
  { m := 10, n := 14, s := 2, t := 2, u := 42, step := .dgh22 7 (-12) [(2, .base 2), (1, .dgh 2 1 3)] },
  { m := 29, n := 29, s := 3, t := 3, u := 336, step := .neighSq 15 (-174) 1 0 [(11, 3), (12, 2), (13, 1), (14, 0)] },
  { m := 14, n := 28, s := 3, t := 2, u := 143, step := .colDel 4 5 },
  { m := 13, n := 28, s := 3, t := 2, u := 134, step := .colDel 5 15 },
  { m := 12, n := 28, s := 3, t := 2, u := 126, step := .colDel 13 21 },
  { m := 11, n := 28, s := 3, t := 2, u := 119, step := .neighRect (-305) (1042) (-1098) (-2660) 122 0 0 11 [(9, 26), (10, 23), (11, 17)] [] },
  { m := 28, n := 28, s := 3, t := 3, u := 318, step := .neighSq 16 (-182) 1 0 [(11, 5), (12, 4), (13, 3), (14, 0)] },
  { m := 14, n := 27, s := 3, t := 2, u := 138, step := .colDel 3 0 },
  { m := 14, n := 24, s := 3, t := 2, u := 123, step := .neighRect (-79896) (336900) (-368238) (-1010700) 33690 0 4423 0 [(10, 0)] [] },
  { m := 10, n := 13, s := 2, t := 2, u := 40, step := .dgh22 7 (-12) [(2, .base 2), (1, .dgh 2 1 3)] },
  { m := 13, n := 27, s := 3, t := 2, u := 130, step := .colDel 4 8 },
  { m := 12, n := 27, s := 3, t := 2, u := 122, step := .colDel 12 14 },
  { m := 11, n := 27, s := 3, t := 2, u := 116, step := .colDel 2 9 },
  { m := 27, n := 27, s := 3, t := 3, u := 300, step := .neighSq 14 (-156) 1 0 [(11, 2), (12, 1), (13, 0)] },
  { m := 13, n := 26, s := 3, t := 2, u := 126, step := .colDel 3 4 },
  { m := 12, n := 26, s := 3, t := 2, u := 118, step := .colDel 11 10 },
  { m := 11, n := 26, s := 3, t := 2, u := 112, step := .colDel 1 5 },
  { m := 26, n := 26, s := 3, t := 3, u := 282, step := .neighSq 59 (-642) 4 0 [(11, 4), (12, 3), (13, 0)] },
  { m := 13, n := 25, s := 3, t := 2, u := 122, step := .colDel 2 0 },
  { m := 13, n := 23, s := 3, t := 2, u := 114, step := .rowDel 1 0 },
  { m := 12, n := 23, s := 3, t := 2, u := 106, step := .colDel 8 5 },
  { m := 12, n := 25, s := 3, t := 2, u := 114, step := .colDel 10 4 },
  { m := 11, n := 25, s := 3, t := 2, u := 108, step := .neighRect (-1765) (5659) (-6354) (-14175) 706 0 0 0 [(9, 9), (10, 6), (11, 0)] [] },
  { m := 10, n := 11, s := 2, t := 2, u := 36, step := .rowDelRoman 8 2 },
  { m := 25, n := 25, s := 3, t := 3, u := 265, step := .neighSq 13 (-138) 1 0 [(10, 5), (11, 2), (12, 0)] },
  { m := 12, n := 24, s := 3, t := 2, u := 110, step := .colDel 9 0 },
  { m := 12, n := 15, s := 3, t := 2, u := 74, step := .neighRect (-9690) (47850) (-42945) (-143550) 4785 0 917 0 [] [] },
  { m := 11, n := 24, s := 3, t := 2, u := 105, step := .colDel 5 0 },
  { m := 11, n := 19, s := 3, t := 2, u := 85, step := .neighRect (-9800) (34280) (-33560) (-85700) 4285 0 314 0 [(8, 4), (9, 3), (10, 0)] [] },
  { m := 10, n := 10, s := 2, t := 2, u := 34, step := .rowDel 2 3 },
  { m := 10, n := 24, s := 3, t := 2, u := 98, step := .neighRect (-518) (1878) (-1776) (-4780) 222 0 0 17 [(8, 4), (9, 3), (10, 1), (11, 0)] [] },
  { m := 9, n := 11, s := 2, t := 2, u := 33, step := .rowDelRoman 8 1 },
  { m := 9, n := 10, s := 2, t := 2, u := 31, step := .rowDel 1 0 },
  { m := 8, n := 10, s := 2, t := 2, u := 28, step := .dgh22 7 (-12) [(2, .base 2), (1, .dgh 2 1 3)] },
  { m := 9, n := 9, s := 2, t := 2, u := 29, step := .rowDel 1 0 },
  { m := 8, n := 9, s := 2, t := 2, u := 26, step := .dgh22 7 (-12) [(2, .base 2), (1, .dgh 2 1 3)] },
  { m := 15, n := 15, s := 3, t := 3, u := 120, step := .rowDel 3 0 },
  { m := 12, n := 15, s := 3, t := 3, u := 96, step := .neighRect (0) (12648) (-36288) (-52220) 1134 243 0 17 [(8, 3), (9, 2), (10, 0)] [] },
  { m := 10, n := 11, s := 3, t := 2, u := 50, step := .colDel 1 0 },
  { m := 10, n := 10, s := 2, t := 3, u := 46, step := .rowDelRoman 8 2 },
  { m := 9, n := 11, s := 3, t := 2, u := 47, step := .colDel 2 4 },
  { m := 8, n := 11, s := 3, t := 2, u := 44, step := .colDel 1 4 },
  { m := 14, n := 14, s := 3, t := 3, u := 105, step := .rowDel 3 0 },
  { m := 11, n := 14, s := 3, t := 3, u := 84, step := .neighRect (-31) (787) (-1864) (-3125) 71 13 0 0 [(7, 3), (8, 2), (9, 0)] [] },
  { m := 9, n := 10, s := 3, t := 2, u := 43, step := .colDel 1 0 },
  { m := 9, n := 9, s := 2, t := 3, u := 39, step := .rowDelRoman 5 4 },
  { m := 8, n := 10, s := 3, t := 2, u := 40, step := .neighRect (1) (38) (-51) (-110) 5 1 1 0 [] [] },
  { m := 7, n := 10, s := 3, t := 2, u := 37, step := .colDelRoman 8 2 },
  { m := 13, n := 13, s := 3, t := 3, u := 92, step := .neighSq 7 (-50) 1 0 [] },
  { m := 10, n := 10, s := 3, t := 3, u := 60, step := .rowDel 1 0 },
  { m := 9, n := 10, s := 3, t := 3, u := 54, step := .neighRect (4) (17) (-48) (-72) 2 1 0 0 [(6, 0)] [] },
  { m := 6, n := 8, s := 3, t := 2, u := 27, step := .colDel 2 0 },
  { m := 6, n := 6, s := 2, t := 3, u := 21, step := .rowDelRoman 5 1 },
  { m := 7, n := 7, s := 3, t := 3, u := 33, step := .rowDel 1 0 },
  { m := 6, n := 7, s := 3, t := 3, u := 29, step := .neighRect (0) (348) (-264) (-1084) 24 6 0 29 [] [] }
]

private theorem asymTable_valid : ∀ e ∈ asymTable, ValidEntry e := by
  have h210 : ∀ e ∈ asymTable.drop 210, ValidEntry e := by
    simp [show asymTable.drop 210 = [] from rfl]
  have h195 := checkChunk 15 195 rfl h210
  have h180 := checkChunk 15 180 rfl h195
  have h165 := checkChunk 15 165 rfl h180
  have h150 := checkChunk 15 150 rfl h165
  have h145 := checkChunk 5 145 rfl h150
  have h140 := checkChunk 5 140 rfl h145
  have h135 := checkChunk 5 135 rfl h140
  have h120 := checkChunk 15 120 rfl h135
  have h105 := checkChunk 15 105 rfl h120
  have h90 := checkChunk 15 90 rfl h105
  have h75 := checkChunk 15 75 rfl h90
  have h60 := checkChunk 15 60 rfl h75
  have h45 := checkChunk 15 45 rfl h60
  have h30 := checkChunk 15 30 rfl h45
  have h15 := checkChunk 15 15 rfl h30
  exact checkChunk 15 0 rfl h15

private theorem asym_table_cert (idx : ℕ) {n t u : ℕ} {step : AsymStep}
    (h : asymTable[idx]? = some { m := n, n := n, s := t, t := t, u := u, step := step }) :
    UpperBound n t u := by
  exact upperBound_of_asym (asymTable_valid _ (List.mem_of_getElem? h))

public theorem upper_7_3_33 : UpperBound 7 3 33 := asym_table_cert 205 rfl
public theorem upper_10_3_60 : UpperBound 10 3 60 := asym_table_cert 201 rfl
public theorem upper_13_3_92 : UpperBound 13 3 92 := asym_table_cert 200 rfl
public theorem upper_14_3_105 : UpperBound 14 3 105 := asym_table_cert 194 rfl
public theorem upper_15_3_120 : UpperBound 15 3 120 := asym_table_cert 188 rfl
public theorem upper_25_3_265 : UpperBound 25 3 265 := asym_table_cert 176 rfl
public theorem upper_26_3_282 : UpperBound 26 3 282 := asym_table_cert 169 rfl
public theorem upper_27_3_300 : UpperBound 27 3 300 := asym_table_cert 165 rfl
public theorem upper_28_3_318 : UpperBound 28 3 318 := asym_table_cert 158 rfl
public theorem upper_29_3_336 : UpperBound 29 3 336 := asym_table_cert 153 rfl
public theorem upper_30_3_356 : UpperBound 30 3 356 := asym_table_cert 145 rfl
public theorem upper_10_4_74 : UpperBound 10 4 74 := asym_table_cert 140 rfl
public theorem upper_15_4_150 : UpperBound 15 4 150 := asym_table_cert 121 rfl
public theorem upper_16_4_167 : UpperBound 16 4 167 := asym_table_cert 117 rfl
public theorem upper_17_4_185 : UpperBound 17 4 185 := asym_table_cert 104 rfl
public theorem upper_18_4_205 : UpperBound 18 4 205 := asym_table_cert 99 rfl
public theorem upper_15_5_171 : UpperBound 15 5 171 := asym_table_cert 53 rfl
public theorem upper_16_5_192 : UpperBound 16 5 192 := asym_table_cert 43 rfl
public theorem upper_18_5_238 : UpperBound 18 5 238 := asym_table_cert 0 rfl


end LeapsInBounds.Proofs.ZarankiewiczUpperDGH
