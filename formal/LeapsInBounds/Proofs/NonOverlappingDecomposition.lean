module

public import LeapsInBounds.Statements.NonOverlappingCode
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Structural decomposition of binary non-overlapping codes

Formalizes the nested partition decomposition of Fimmel et al. (2019),
Stanovnik, Moškon and Mraz (2024), and Blackburn (2026, Section 2):

For every nonempty binary non-overlapping code `C` of length `n ≥ 2`, there exist
non-negative integers `l i, r i` (`1 ≤ i ≤ n - 1`) such that:
- `l 1 = 1` and `r 1 = 1`,
- `l i + r i = ∑ j ∈ Finset.Icc 1 (i - 1), l j * r (i - j)` for `2 ≤ i ≤ n - 1`,
- `C.card ≤ ∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j)`.
-/

namespace LeapsInBounds.Proofs.NonOverlappingDecomposition

open Finset LeapsInBounds.NonOverlappingCode

/-- Convert a fixed-length binary word `Fin n → Fin 2` to `List (Fin 2)`. -/
private def toWord {n : ℕ} (u : Fin n → Fin 2) : List (Fin 2) :=
  List.ofFn u

private theorem toWord_length {n : ℕ} (u : Fin n → Fin 2) : (toWord u).length = n := by
  simp [toWord]

private theorem toWord_injective {n : ℕ} : Function.Injective (@toWord n) :=
  List.ofFn_injective

/-- Two variable-length word sets `(X, Y)` are balanced if no nonempty proper suffix
of `x ∈ X` is a proper prefix of `y ∈ Y`. -/
private def Balanced (X Y : Finset (List (Fin 2))) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ s : List (Fin 2), s ≠ [] → s <:+ x → s <+: y → s = x ∨ s = y

/-- Convert a list-level overlap into `NonOverlappingCode.Overlaps`. -/
private theorem overlaps_of_prefix_suffix {n : ℕ} {u v : Fin n → Fin 2}
    {s : List (Fin 2)} (hs_pos : 0 < s.length) (hs_lt : s.length < n)
    (hpre : s <+: toWord u) (hsuf : s <:+ toWord v) : Overlaps u v := by
  refine ⟨s.length, hs_pos, hs_lt, ?_⟩
  intro i hi
  obtain ⟨t1, ht1⟩ := hpre
  obtain ⟨t2, ht2⟩ := hsuf
  have ht2_len : t2.length = n - s.length := by
    have := congrArg List.length ht2
    simp [toWord] at this
    omega
  have h1 : (toWord u)[i]'(by simp [toWord]; omega) = s[i]'hi := by
    have hget := congrArg (fun l => l[i]?) ht1
    rw [List.getElem?_append_left hi] at hget
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [toWord_length]; omega)] at hget
    exact (Option.some.inj hget).symm
  have h2 : (toWord v)[n - s.length + i]'(by simp [toWord]; omega) = s[i]'hi := by
    have hget := congrArg (fun l => l[t2.length + i]?) ht2
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hget
    have hidx : t2.length + i = n - s.length + i := by omega
    rw [hidx, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [toWord_length]; omega)] at hget
    exact (Option.some.inj hget).symm
  have hu : (toWord u)[i]'(by simp [toWord]; omega) = u ⟨i, by omega⟩ := by
    unfold toWord; rw [List.getElem_ofFn]
  have hv : (toWord v)[n - s.length + i]'(by simp [toWord]; omega) = v ⟨n - s.length + i, by omega⟩ := by
    unfold toWord; rw [List.getElem_ofFn]
  rw [← hu, ← hv, h1, h2]

private theorem flatten_map_singleton {α : Type*} (l : List α) :
    (l.map (fun b => [b])).flatten = l := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [ih]

private theorem singleton_getElem_zero_prefix {α : Type*} (l : List α) (h : 0 < l.length) :
    [l[0]'h] <+: l := by
  cases l with
  | nil => simp at h
  | cons a tl => exact ⟨tl, rfl⟩

private theorem getElem_zero_prefix_flatten {α : Type*} (xs : List (List α)) (h : 0 < xs.length) :
    xs[0]'h <+: xs.flatten := by
  cases xs with
  | nil => simp at h
  | cons a tl => exact ⟨tl.flatten, rfl⟩

private theorem length_le_flatten_of_mem {α : Type*} {xs : List (List α)} {x : List α}
    (hx : x ∈ xs) : x.length ≤ xs.flatten.length := by
  induction xs with
  | nil => simp at hx
  | cons a tl ih =>
    simp only [List.mem_cons] at hx
    simp only [List.flatten_cons, List.length_append]
    rcases hx with rfl | hx
    · omega
    · have := ih hx; omega

section Construction

variable (W : Finset (List (Fin 2)))

set_option linter.unusedVariables false in
/-- Inductive family `X i` of length-`i` words (`i ≥ 1`), with `X 0 = ∅` and `X 1 = {[0], [1]}`. -/
private def Xset : ℕ → Finset (List (Fin 2))
  | 0 => ∅
  | 1 => {[0], [1]}
  | i + 2 =>
    (Finset.Icc 1 (i + 1)).attach.biUnion fun ⟨a, ha⟩ =>
      let La := (Xset a).filter (fun w => ∃ u ∈ W, w <+: u)
      let Rb := (Xset (i + 2 - a)).filter (fun w => ¬ ∃ u ∈ W, w <+: u)
      (La ×ˢ Rb).image (fun p => p.1 ++ p.2)
termination_by k => k
decreasing_by
  · rw [Finset.mem_Icc] at ha; omega
  · rw [Finset.mem_Icc] at ha; omega

private def Lset (i : ℕ) : Finset (List (Fin 2)) :=
  (Xset W i).filter (fun w => ∃ u ∈ W, w <+: u)

private def Rset (i : ℕ) : Finset (List (Fin 2)) :=
  (Xset W i).filter (fun w => ¬ ∃ u ∈ W, w <+: u)

private theorem Xset_zero : Xset W 0 = ∅ := by rw [Xset]
private theorem Xset_one : Xset W 1 = {[0], [1]} := by rw [Xset]

private theorem Xset_succ_succ (i : ℕ) :
    Xset W (i + 2) =
      (Finset.Icc 1 (i + 1)).biUnion fun a =>
        (Lset W a ×ˢ Rset W (i + 2 - a)).image (fun p => p.1 ++ p.2) := by
  conv_lhs => rw [Xset]
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, exists_prop, Lset, Rset]

private theorem Lset_subset_Xset (i : ℕ) : Lset W i ⊆ Xset W i :=
  Finset.filter_subset _ _

private theorem Rset_subset_Xset (i : ℕ) : Rset W i ⊆ Xset W i :=
  Finset.filter_subset _ _

private theorem disjoint_Lset_Rset (i : ℕ) : Disjoint (Lset W i) (Rset W i) := by
  rw [Finset.disjoint_left]
  intro w hL hR
  exact (Finset.mem_filter.mp hR).2 (Finset.mem_filter.mp hL).2

private theorem Lset_union_Rset (i : ℕ) : Lset W i ∪ Rset W i = Xset W i := by
  ext w
  simp only [Lset, Rset, Finset.mem_union, Finset.mem_filter]
  by_cases h : ∃ u ∈ W, w <+: u <;> simp [h]

private theorem card_Lset_add_Rset (i : ℕ) :
    (Lset W i).card + (Rset W i).card = (Xset W i).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_Lset_Rset W i), Lset_union_Rset]

private theorem mem_Xset_one_singleton (b : Fin 2) : [b] ∈ Xset W 1 := by
  rw [Xset_one]
  match b with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp

private theorem mem_Xset_length : ∀ {i : ℕ} {w : List (Fin 2)}, w ∈ Xset W i → w.length = i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro w hw
    match i with
    | 0 => rw [Xset_zero] at hw; simp at hw
    | 1 =>
      rw [Xset_one] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> rfl
    | k + 2 =>
      rw [Xset_succ_succ] at hw
      rcases Finset.mem_biUnion.mp hw with ⟨a, ha, hw'⟩
      rcases Finset.mem_image.mp hw' with ⟨⟨u, v⟩, huv, rfl⟩
      rw [Finset.mem_product] at huv
      rw [Finset.mem_Icc] at ha
      have hu := ih a (by omega) (Lset_subset_Xset W a huv.1)
      have hv := ih (k + 2 - a) (by omega) (Rset_subset_Xset W (k + 2 - a) huv.2)
      simp [hu, hv]; omega

private theorem mem_Lset_length {i : ℕ} {w : List (Fin 2)} (hw : w ∈ Lset W i) : w.length = i :=
  mem_Xset_length W (Lset_subset_Xset W i hw)

private theorem mem_Rset_length {i : ℕ} {w : List (Fin 2)} (hw : w ∈ Rset W i) : w.length = i :=
  mem_Xset_length W (Rset_subset_Xset W i hw)

private theorem mem_Xset_of_Lset_Rset {a b : ℕ} {u v : List (Fin 2)}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : u ∈ Lset W a) (hv : v ∈ Rset W b) :
    u ++ v ∈ Xset W (a + b) := by
  obtain ⟨k, hk⟩ : ∃ k, a + b = k + 2 := ⟨a + b - 2, by omega⟩
  rw [hk, Xset_succ_succ]
  refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha, by omega⟩, ?_⟩
  refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, ?_⟩, rfl⟩
  have hsub : k + 2 - a = b := by omega
  rwa [hsub]

/-- Helper: if `s` is a suffix of `w0 ++ w1` with `s.length > w1.length`,
then `s = σ ++ w1` for a nonempty suffix `σ` of `w0`. -/
private theorem suffix_append_of_gt {α : Type*} {w0 w1 s : List α}
    (hsuf : s <:+ w0 ++ w1) (hgt : w1.length < s.length) :
    ∃ σ : List α, σ ≠ [] ∧ σ <:+ w0 ∧ s = σ ++ w1 := by
  obtain ⟨t, ht⟩ := hsuf
  have hlen : t.length < w0.length := by
    have := congrArg List.length ht
    simp at this
    omega
  refine ⟨w0.drop t.length, ?_, List.drop_suffix t.length w0, ?_⟩
  · intro hemp
    have := congrArg List.length hemp
    simp at this; omega
  · have h1 := congrArg (List.drop t.length) ht
    rw [List.drop_left, List.drop_append_of_le_length (by omega)] at h1
    exact h1

/-- Helper: if `s` is a suffix of `w0 ++ w1` with `s.length ≤ w1.length`,
then `s` is a suffix of `w1`. -/
private theorem suffix_of_suffix_append_le {α : Type*} {w0 w1 s : List α}
    (hsuf : s <:+ w0 ++ w1) (hle : s.length ≤ w1.length) : s <:+ w1 := by
  obtain ⟨t, ht⟩ := hsuf
  have hlen : w0.length ≤ t.length := by
    have := congrArg List.length ht
    simp at this
    omega
  refine ⟨t.drop w0.length, ?_⟩
  have h1 := congrArg (List.drop w0.length) ht
  rw [List.drop_left, List.drop_append_of_le_length hlen] at h1
  exact h1

/-- Helper: if `p` is a prefix of `w0 ++ w1` with `p.length > w0.length`,
then `p = w0 ++ π` for a nonempty prefix `π` of `w1`. -/
private theorem prefix_append_of_gt {α : Type*} {w0 w1 p : List α}
    (hpre : p <+: w0 ++ w1) (hgt : w0.length < p.length) :
    ∃ π : List α, π ≠ [] ∧ π <+: w1 ∧ p = w0 ++ π := by
  obtain ⟨t, ht⟩ := hpre
  have h1 := congrArg (List.take w0.length) ht
  rw [List.take_append_of_le_length (by omega), List.take_left] at h1
  have h2 := congrArg (List.drop w0.length) ht
  rw [List.drop_append_of_le_length (by omega), List.drop_left] at h2
  refine ⟨p.drop w0.length, ?_, ⟨t, h2⟩, ?_⟩
  · intro hemp
    have := congrArg List.length hemp
    simp at this; omega
  · calc p = p.take w0.length ++ p.drop w0.length := (List.take_append_drop w0.length p).symm
      _ = w0 ++ p.drop w0.length := by rw [h1]

/-- Helper: if `p` is a prefix of `w0 ++ w1` with `p.length ≤ w0.length`,
then `p` is a prefix of `w0`. -/
private theorem prefix_of_prefix_append_le {α : Type*} {w0 w1 p : List α}
    (hpre : p <+: w0 ++ w1) (hle : p.length ≤ w0.length) : p <+: w0 := by
  obtain ⟨t, ht⟩ := hpre
  have h1 := congrArg (List.take w0.length) ht
  rw [List.take_left, List.take_append] at h1
  have htp : p.take w0.length = p := List.take_of_length_le hle
  rw [htp] at h1
  exact ⟨t.take (w0.length - p.length), h1⟩

/-- Helper: if `s` is a suffix of `w0 ++ w1` and `s.length = w1.length`, then `s = w1`. -/
private theorem suffix_eq_of_length_eq {α : Type*} {w0 w1 s : List α}
    (hsuf : s <:+ w0 ++ w1) (heq : s.length = w1.length) : s = w1 := by
  obtain ⟨t, ht⟩ := hsuf
  have hlen : t.length = w0.length := by
    have := congrArg List.length ht
    simp at this; omega
  have h1 := congrArg (List.drop w0.length) ht
  rw [List.drop_left, ← hlen, List.drop_left] at h1
  exact h1

/-- Helper: if `p` is a prefix of `w0 ++ w1` and `p.length = w0.length`, then `p = w0`. -/
private theorem prefix_eq_of_length_eq {α : Type*} {w0 w1 p : List α}
    (hpre : p <+: w0 ++ w1) (heq : p.length = w0.length) : p = w0 := by
  obtain ⟨t, ht⟩ := hpre
  have h1 := congrArg (List.take w0.length) ht
  rw [List.take_left, ← heq, List.take_left] at h1
  exact h1

/-- **Theorem 2** (Blackburn 2026 / Fimmel et al. 2019):
for all `i, j ≥ 2`, the pair `(Xset W i, Xset W j)` is balanced. -/
private theorem balanced_Xset :
    ∀ r : ℕ, ∀ i j : ℕ, i + j = r → 2 ≤ i → 2 ≤ j → Balanced (Xset W i) (Xset W j) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro i j hij hi hj w hw w' hw' s hs_ne hsuf hpre
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    rw [Xset_succ_succ] at hw hw'
    rcases Finset.mem_biUnion.mp hw with ⟨i0, hi0, hw1⟩
    rcases Finset.mem_image.mp hw1 with ⟨⟨w0, w1⟩, hw01, rfl⟩
    rw [Finset.mem_product] at hw01
    rw [Finset.mem_Icc] at hi0
    rcases Finset.mem_biUnion.mp hw' with ⟨j0, hj0, hw'1⟩
    rcases Finset.mem_image.mp hw'1 with ⟨⟨w0', w1'⟩, hw01', rfl⟩
    rw [Finset.mem_product] at hw01'
    rw [Finset.mem_Icc] at hj0
    dsimp only at hsuf hpre ⊢
    have hw0_len : w0.length = i0 := mem_Lset_length W hw01.1
    have hw1_len : w1.length = i' + 2 - i0 := mem_Rset_length W hw01.2
    have hw0'_len : w0'.length = j0 := mem_Lset_length W hw01'.1
    have hw1'_len : w1'.length = j' + 2 - j0 := mem_Rset_length W hw01'.2
    have hs_pos : 0 < s.length := List.length_pos_iff.mpr hs_ne
    by_cases hgt1 : w1.length < s.length
    · -- Case 1: |s| > |w1|
      obtain ⟨σ, hσ_ne, hσ_suf, hs_eq⟩ := suffix_append_of_gt hsuf hgt1
      have hσ_pre : σ <+: w0' ++ w1' := by
        obtain ⟨t, ht⟩ := hpre
        exact ⟨w1 ++ t, by rw [← List.append_assoc, ← hs_eq]; exact ht⟩
      have hσ_or : σ = w0 ∨ σ = w0' ++ w1' := by
        by_cases hi0_ge : 2 ≤ i0
        · exact ih (i0 + (j' + 2)) (by omega) i0 (j' + 2) rfl hi0_ge (by omega)
            w0 (Lset_subset_Xset W i0 hw01.1) (w0' ++ w1')
            (by rw [Xset_succ_succ]; exact Finset.mem_biUnion.mpr ⟨j0, Finset.mem_Icc.mpr hj0,
              Finset.mem_image.mpr ⟨(w0', w1'), Finset.mem_product.mpr hw01', rfl⟩⟩)
            σ hσ_ne hσ_suf hσ_pre
        · have hlen1 : w0.length = 1 := by omega
          have hσ_le : σ.length ≤ 1 := by
            have := hσ_suf.length_le; omega
          have hσ_pos : 0 < σ.length := List.length_pos_iff.mpr hσ_ne
          left
          obtain ⟨t, ht⟩ := hσ_suf
          have ht0 : t = [] := by
            have := congrArg List.length ht; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
          simpa [ht0] using ht
      rcases hσ_or with rfl | hσ_eq
      · left; exact hs_eq
      · exfalso
        have h1 : s.length ≤ (w0' ++ w1').length := hpre.length_le
        have h2 : s.length = σ.length + w1.length := by rw [hs_eq, List.length_append]
        rw [hσ_eq] at h2; omega
    · by_cases hlt1 : s.length < w1.length
      · -- Case 2: |s| < |w1|
        have hs_suf1 : s <:+ w1 := suffix_of_suffix_append_le hsuf (by omega)
        have hi1_ge : 2 ≤ i' + 2 - i0 := by omega
        have hs_or := ih ((i' + 2 - i0) + (j' + 2)) (by omega) (i' + 2 - i0) (j' + 2) rfl hi1_ge (by omega)
          w1 (Rset_subset_Xset W _ hw01.2) (w0' ++ w1')
          (by rw [Xset_succ_succ]; exact Finset.mem_biUnion.mpr ⟨j0, Finset.mem_Icc.mpr hj0,
            Finset.mem_image.mpr ⟨(w0', w1'), Finset.mem_product.mpr hw01', rfl⟩⟩)
          s hs_ne hs_suf1 hpre
        rcases hs_or with h1 | h2
        · exfalso; rw [h1] at hlt1; omega
        · right; exact h2
      · -- Case 3: |s| = |w1|
        have heq1 : s.length = w1.length := by omega
        have hs_eq_w1 : s = w1 := suffix_eq_of_length_eq hsuf heq1
        by_cases heq2 : s.length = w0'.length
        · -- Subcase 3a: |s| = |w0'| -> w1 = w0' ∈ R ∩ L, contradiction
          exfalso
          have hs_eq_w0' : s = w0' := prefix_eq_of_length_eq hpre heq2
          have hdim : i' + 2 - i0 = j0 := by omega
          have hmemL : s ∈ Lset W j0 := hs_eq_w0' ▸ hw01'.1
          have hmemR : s ∈ Rset W j0 := by rw [← hdim]; exact hs_eq_w1 ▸ hw01.2
          exact Finset.disjoint_left.mp (disjoint_Lset_Rset W j0) hmemL hmemR
        · by_cases hgt2 : w0'.length < s.length
          · -- Subcase 3b: |s| > |w0'|
            obtain ⟨π, hπ_ne, hπ_pre, hs_eq⟩ := prefix_append_of_gt hpre hgt2
            have hπ_suf : π <:+ w0 ++ w1 := by
              obtain ⟨t, ht⟩ := hsuf
              exact ⟨t ++ w0', by rw [List.append_assoc, ← hs_eq]; exact ht⟩
            have hπ_or : π = w0 ++ w1 ∨ π = w1' := by
              by_cases hj1_ge : 2 ≤ j' + 2 - j0
              · exact ih ((i' + 2) + (j' + 2 - j0)) (by omega) (i' + 2) (j' + 2 - j0) rfl (by omega) hj1_ge
                  (w0 ++ w1)
                  (by rw [Xset_succ_succ]; exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_Icc.mpr hi0,
                    Finset.mem_image.mpr ⟨(w0, w1), Finset.mem_product.mpr hw01, rfl⟩⟩)
                  w1' (Rset_subset_Xset W _ hw01'.2)
                  π hπ_ne hπ_suf hπ_pre
              · have hlen1 : w1'.length = 1 := by omega
                have hπ_le : π.length ≤ 1 := by
                  have := hπ_pre.length_le; omega
                have hπ_pos : 0 < π.length := List.length_pos_iff.mpr hπ_ne
                right
                obtain ⟨t, ht⟩ := hπ_pre
                have ht0 : t = [] := by
                  have := congrArg List.length ht; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
                simpa [ht0] using ht
            rcases hπ_or with hπ_eq | rfl
            · exfalso
              have h1 : s.length ≤ (w0 ++ w1).length := hsuf.length_le
              have h2 : s.length = w0'.length + π.length := by rw [hs_eq, List.length_append]
              rw [hπ_eq] at h2; omega
            · right; exact hs_eq
          · -- Subcase 3c: |s| < |w0'|
            have hs_pre0 : s <+: w0' := prefix_of_prefix_append_le hpre (by omega)
            have hj0_ge : 2 ≤ j0 := by omega
            have hs_or := ih ((i' + 2) + j0) (by omega) (i' + 2) j0 rfl (by omega) hj0_ge
              (w0 ++ w1)
              (by rw [Xset_succ_succ]; exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_Icc.mpr hi0,
                Finset.mem_image.mpr ⟨(w0, w1), Finset.mem_product.mpr hw01, rfl⟩⟩)
              w0' (Lset_subset_Xset W j0 hw01'.1)
              s hs_ne hsuf hs_pre0
            rcases hs_or with h1 | h2
            · left; exact h1
            · exact absurd (congrArg List.length h2) heq2

/-- **Corollary 5**: The union defining `Xset W i` is disjoint, so
`(Xset W i).card = ∑ a ∈ Icc 1 (i - 1), (Lset W a).card * (Rset W (i - a)).card`. -/
private theorem card_Xset_eq_sum {i : ℕ} (hi : 2 ≤ i) :
    (Xset W i).card = ∑ a ∈ Finset.Icc 1 (i - 1), (Lset W a).card * (Rset W (i - a)).card := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  rw [Xset_succ_succ]
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, Finset.mem_product] at hp1 hp2
    have hlen1 : p1.1.length = a := mem_Lset_length W hp1.1
    have hlen2 : p2.1.length = a := mem_Lset_length W hp2.1
    have h1 := List.append_inj heq (hlen1.trans hlen2.symm)
    exact Prod.ext h1.1 h1.2
  · intro a ha b hb hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hwa hwb
    rcases Finset.mem_image.mp hwa with ⟨⟨u1, v1⟩, hp1, rfl⟩
    rcases Finset.mem_image.mp hwb with ⟨⟨u2, v2⟩, hp2, heq⟩
    rw [Finset.mem_product] at hp1 hp2
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    suffices hlt : ∀ {a b : ℕ} {u1 v1 u2 v2 : List (Fin 2)},
        1 ≤ a → a < b → b ≤ k + 1 →
        u1 ∈ Lset W a → v1 ∈ Rset W (k + 2 - a) →
        u2 ∈ Lset W b → v2 ∈ Rset W (k + 2 - b) →
        u2 ++ v2 = u1 ++ v1 → False by
      rcases lt_or_gt_of_ne hab with h | h
      · exact hlt ha.1 h hb.2 hp1.1 hp1.2 hp2.1 hp2.2 heq
      · exact hlt hb.1 h ha.2 hp2.1 hp2.2 hp1.1 hp1.2 heq.symm
    intro a b u1 v1 u2 v2 ha1 hab hb1 hu1m hv1m hu2m hv2m heq'
    have hu1l : u1.length = a := mem_Lset_length W hu1m
    have hv1l : v1.length = k + 2 - a := mem_Rset_length W hv1m
    have hu2l : u2.length = b := mem_Lset_length W hu2m
    have hv2l : v2.length = k + 2 - b := mem_Rset_length W hv2m
    have hpre : u2 <+: u1 ++ v1 := ⟨v2, heq'⟩
    obtain ⟨t, ht_ne, ht_pre, hu2_eq⟩ := prefix_append_of_gt hpre (by omega)
    have ht_suf : t <:+ u2 := ⟨u1, hu2_eq.symm⟩
    have hbal := balanced_Xset W (b + (k + 2 - a)) b (k + 2 - a) rfl (by omega) (by omega)
      u2 (Lset_subset_Xset W b hu2m) v1 (Rset_subset_Xset W _ hv1m) t ht_ne ht_suf ht_pre
    have ht_len : t.length = b - a := by
      have := congrArg List.length hu2_eq; simp at this; omega
    rcases hbal with h1 | h2
    · have := congrArg List.length h1; omega
    · have := congrArg List.length h2; omega

/-- Helper: in any list of length `≥ 2` where the first element satisfies `P` and the last
element does not satisfy `P`, there is an adjacent pair `(j, j + 1)` with `P (xs[j])` and `¬ P (xs[j+1])`. -/
private theorem exists_adj_transition {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ (xs : List α) (hlen : 2 ≤ xs.length),
      P (xs[0]'(by omega)) → ¬ P (xs[xs.length - 1]'(by omega)) →
      ∃ j : ℕ, ∃ hj : j + 1 < xs.length, P (xs[j]'(by omega)) ∧ ¬ P (xs[j + 1]'hj) := by
  intro xs
  induction xs with
  | nil => intro h; simp at h
  | cons a tl ih =>
    intro hlen hfirst hlast
    match tl with
    | [] => simp at hlen
    | b :: rest =>
      by_cases hb : P b
      · have hlen' : 2 ≤ (b :: rest).length := by
          cases rest with
          | nil =>
            exfalso
            simp only [List.length_cons, List.length_nil] at hlast
            exact hlast hb
          | cons _ _ => simp
        obtain ⟨j, hj, h1, h2⟩ := ih hlen' hb (by simpa using hlast)
        exact ⟨j + 1, by simpa using Nat.succ_lt_succ hj, h1, h2⟩
      · exact ⟨0, by simp, hfirst, hb⟩

/-- **Corollary 4 (inclusion direction)**: every word `w ∈ W` belongs to `Xset W n`. -/
private theorem mem_Xset_of_mem {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Fin n → Fin 2)} (hC : IsNonOverlapping C)
    {u : Fin n → Fin 2} (hu : u ∈ C) :
    toWord u ∈ Xset (C.image toWord) n := by
  let W := C.image toWord
  have hno_overlap : ∀ s : List (Fin 2), 0 < s.length → s.length < n →
      s <:+ toWord u → ¬ ∃ v ∈ W, s <+: v := by
    intro s hs_pos hs_lt hsuf ⟨v, hv, hpre⟩
    rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
    exact hC v0 hv0 u hu (overlaps_of_prefix_suffix hs_pos hs_lt hpre hsuf)
  suffices hdecomp : ∀ (k : ℕ) (xs : List (List (Fin 2))),
      (hk_len : xs.length = k) → (hk2 : 2 ≤ k) → xs.flatten = toWord u →
      (∀ x ∈ xs, 1 ≤ x.length ∧ x ∈ Xset W x.length) →
      (∃ v ∈ W, (xs[0]'(by omega)) <+: v) →
      (¬ ∃ v ∈ W, (xs[xs.length - 1]'(by omega)) <+: v) →
      toWord u ∈ Xset W n by
    let xs0 : List (List (Fin 2)) := (toWord u).map (fun b => [b])
    have hlen0 : xs0.length = n := by simp [xs0, toWord]
    have hflat0 : xs0.flatten = toWord u := flatten_map_singleton (toWord u)
    have hmem0 : ∀ x ∈ xs0, 1 ≤ x.length ∧ x ∈ Xset W x.length := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      exact ⟨by simp, mem_Xset_one_singleton W b⟩
    have hfirst0 : ∃ v ∈ W, (xs0[0]'(by omega)) <+: v := by
      refine ⟨toWord u, Finset.mem_image_of_mem _ hu, ?_⟩
      have h0 : xs0[0]'(by omega) = [(toWord u)[0]'(by simp [toWord]; omega)] := by
        simp [xs0]
      rw [h0]
      exact singleton_getElem_zero_prefix (toWord u) (by rw [toWord_length]; omega)
    have hlast0 : ¬ ∃ v ∈ W, (xs0[xs0.length - 1]'(by omega)) <+: v := by
      have hlast_eq : xs0[xs0.length - 1]'(by omega) = [(toWord u)[n - 1]'(by simp [toWord]; omega)] := by
        simp [xs0, hlen0]
      rw [hlast_eq]
      refine hno_overlap _ (by simp) (by simp; omega) ?_
      refine ⟨(toWord u).take (n - 1), ?_⟩
      have h := List.take_append_drop (n - 1) (toWord u)
      have hdrop : (toWord u).drop (n - 1) = [(toWord u)[n - 1]'(by simp [toWord]; omega)] := by
        have hlenu : (toWord u).length = n := toWord_length u
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 1
        exact List.drop_eq_nil_of_le (by omega)
      rwa [hdrop] at h
    exact hdecomp n xs0 hlen0 hn hflat0 hmem0 hfirst0 hlast0
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro xs hlen hk hflat hmem hfirst hlast
    by_cases hk2 : k + 1 = 2
    · match xs with
      | [a, b] =>
        have ha := hmem a (by simp)
        have hb := hmem b (by simp)
        have hab : a.length + b.length = n := by
          have := congrArg List.length hflat
          simpa [toWord] using this
        have haL : a ∈ Lset W a.length := Finset.mem_filter.mpr ⟨ha.2, by simpa using hfirst⟩
        have hbR : b ∈ Rset W b.length := Finset.mem_filter.mpr ⟨hb.2, by simpa using hlast⟩
        have hmemX := mem_Xset_of_Lset_Rset W ha.1 hb.1 haL hbR
        rw [hab] at hmemX
        have hflat2 : a ++ b = toWord u := by simpa using hflat
        rwa [hflat2] at hmemX
      | [] => simp at hlen
      | [_] => simp at hlen; omega
      | _ :: _ :: _ :: _ => simp at hlen; omega
    · classical
      let P : List (Fin 2) → Prop := fun x => ∃ v ∈ W, x <+: v
      obtain ⟨j, hj, hjL, hjR⟩ := exists_adj_transition P xs (by omega) hfirst hlast
      let a := xs[j]'(by omega)
      let b := xs[j + 1]'hj
      let xs' := xs.take j ++ [a ++ b] ++ xs.drop (j + 2)
      have hlen' : xs'.length = k := by
        simp only [xs', List.length_append, List.length_take, List.length_cons, List.length_nil,
          List.length_drop]
        omega
      have hxs_split : xs = xs.take j ++ [a, b] ++ xs.drop (j + 2) := by
        have h1 := (List.take_append_drop j xs).symm
        have h2 : xs.drop j = a :: b :: xs.drop (j + 2) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          congr 1
          rw [List.drop_eq_getElem_cons hj]
        rw [h2] at h1
        simpa [List.append_assoc] using h1
      have hflat' : xs'.flatten = toWord u := by
        rw [← hflat, hxs_split]
        simp [xs', List.flatten_append]
      have hmem' : ∀ x ∈ xs', 1 ≤ x.length ∧ x ∈ Xset W x.length := by
        intro x hx
        simp only [xs', List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact hmem x (List.mem_of_mem_take hx)
        · have ha := hmem a (List.getElem_mem _)
          have hb := hmem b (List.getElem_mem _)
          refine ⟨by simp; omega, ?_⟩
          rw [List.length_append]
          exact mem_Xset_of_Lset_Rset W ha.1 hb.1
            (Finset.mem_filter.mpr ⟨ha.2, hjL⟩)
            (Finset.mem_filter.mpr ⟨hb.2, hjR⟩)
        · exact hmem x (List.mem_of_mem_drop hx)
      have hfirst' : ∃ v ∈ W, (xs'[0]'(by omega)) <+: v := by
        refine ⟨toWord u, Finset.mem_image_of_mem _ hu, ?_⟩
        rw [← hflat']
        exact getElem_zero_prefix_flatten xs' (by omega)
      have hlast' : ¬ ∃ v ∈ W, (xs'[xs'.length - 1]'(by omega)) <+: v := by
        let lastw := xs'[xs'.length - 1]'(by omega)
        have hlast_mem : lastw ∈ xs' := List.getElem_mem _
        have hlast_pos : 0 < lastw.length := by have := (hmem' lastw hlast_mem).1; omega
        have hlast_suf : lastw <:+ toWord u := by
          rw [← hflat']
          have hsp := (List.take_append_drop (xs'.length - 1) xs').symm
          have hdr : xs'.drop (xs'.length - 1) = [lastw] := by
            rw [List.drop_eq_getElem_cons (by omega)]
            congr 1
            exact List.drop_eq_nil_of_le (by omega)
          rw [hdr] at hsp
          refine ⟨(xs'.take (xs'.length - 1)).flatten, ?_⟩
          have := congrArg List.flatten hsp
          simpa [List.flatten_append] using this.symm
        have hlast_lt : lastw.length < n := by
          have hfirst_pos : 0 < (xs'[0]'(by omega)).length := by
            have := (hmem' _ (List.getElem_mem (n := 0) (by omega))).1; omega
          have hsp := (List.take_append_drop (xs'.length - 1) xs').symm
          have hdr : xs'.drop (xs'.length - 1) = [lastw] := by
            rw [List.drop_eq_getElem_cons (by omega)]
            congr 1
            exact List.drop_eq_nil_of_le (by omega)
          rw [hdr] at hsp
          have hflat_len : (xs'.take (xs'.length - 1)).flatten.length + lastw.length = n := by
            have h1 := congrArg (fun l => l.flatten.length) hsp
            rw [hflat', toWord_length] at h1
            simpa [List.flatten_append] using h1.symm
          have htake_pos : 0 < (xs'.take (xs'.length - 1)).flatten.length := by
            have hmem0 : xs'[0]'(by omega) ∈ xs'.take (xs'.length - 1) := by
              have hlen_take : 0 < (xs'.take (xs'.length - 1)).length := by simp; omega
              have hget : (xs'.take (xs'.length - 1))[0]'hlen_take = xs'[0]'(by omega) :=
                List.getElem_take
              rw [← hget]
              exact List.getElem_mem _
            have hle := length_le_flatten_of_mem hmem0
            omega
          omega
        exact hno_overlap lastw hlast_pos hlast_lt hlast_suf
      exact ih xs' hlen' (by omega) hflat' hmem' hfirst' hlast'

end Construction

/-- **Theorem 6** (Blackburn 2026 / Stanovnik–Moškon–Mraz 2024 / Fimmel et al. 2019):
for every nonempty binary non-overlapping code `C` of length `n ≥ 2`, there exist
non-negative integers `l, r : ℕ → ℕ` with `l 1 = 1`, `r 1 = 1`,
`l i + r i = ∑ j ∈ Icc 1 (i - 1), l j * r (i - j)` for `2 ≤ i ≤ n - 1`, and
`C.card ≤ ∑ j ∈ Icc 1 (n - 1), l j * r (n - j)`. -/
public theorem exists_lr_decomposition {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Fin n → Fin 2)} (hC : IsNonOverlapping C) (hne : C.Nonempty) :
    ∃ l r : ℕ → ℕ,
      l 1 = 1 ∧ r 1 = 1 ∧
      (∀ i, 2 ≤ i → i ≤ n - 1 →
        l i + r i = ∑ j ∈ Finset.Icc 1 (i - 1), l j * r (i - j)) ∧
      C.card ≤ ∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j) := by
  let W := C.image toWord
  have hsum1 : (Lset W 1).card + (Rset W 1).card = 2 := by
    rw [card_Lset_add_Rset, Xset_one]
    decide
  obtain ⟨u0, hu0⟩ := hne
  have hL_pos : 1 ≤ (Lset W 1).card := by
    have hmem : [(toWord u0)[0]'(by simp [toWord]; omega)] ∈ Lset W 1 := by
      refine Finset.mem_filter.mpr ⟨mem_Xset_one_singleton W _, toWord u0,
        Finset.mem_image_of_mem _ hu0,
        singleton_getElem_zero_prefix (toWord u0) (by rw [toWord_length]; omega)⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hR_pos : 1 ≤ (Rset W 1).card := by
    have hmem : [(toWord u0)[n - 1]'(by simp [toWord]; omega)] ∈ Rset W 1 := by
      refine Finset.mem_filter.mpr ⟨mem_Xset_one_singleton W _, ?_⟩
      intro ⟨v, hv, hpre⟩
      rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
      have hsuf : [(toWord u0)[n - 1]'(by simp [toWord]; omega)] <:+ toWord u0 := by
        refine ⟨(toWord u0).take (n - 1), ?_⟩
        have h := List.take_append_drop (n - 1) (toWord u0)
        have hdrop : (toWord u0).drop (n - 1) = [(toWord u0)[n - 1]'(by simp [toWord]; omega)] := by
          have hlenu : (toWord u0).length = n := toWord_length u0
          rw [List.drop_eq_getElem_cons (by omega)]
          congr 1
          exact List.drop_eq_nil_of_le (by omega)
        rwa [hdrop] at h
      exact hC v0 hv0 u0 hu0 (overlaps_of_prefix_suffix (by simp) (by simp; omega) hpre hsuf)
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  refine ⟨fun i => (Lset W i).card, fun i => (Rset W i).card, by dsimp; omega, by dsimp; omega, ?_, ?_⟩
  · intro i hi _
    rw [card_Lset_add_Rset, card_Xset_eq_sum W hi]
  · rw [← card_Xset_eq_sum W hn]
    calc C.card = W.card := (Finset.card_image_of_injective C toWord_injective).symm
      _ ≤ (Xset W n).card := Finset.card_le_card fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
          exact mem_Xset_of_mem hn hC hu

end LeapsInBounds.Proofs.NonOverlappingDecomposition
