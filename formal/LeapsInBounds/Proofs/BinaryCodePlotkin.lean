/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors of the source modules: The Tau Ceti contributors, Wentao Li
SPDX-License-Identifier: Apache-2.0
License text in LeapsInBounds/Proofs/SortingNetworkSearch/LICENSE-APACHE.

Adapted by Deldor14 for Leaps in Bounds on 2026-12-05, with Codex. The needed
lemmas are collected in one module, the auxiliary lemmas are specialized to
sums, and the final theorem uses the registry's binary-code statement.
Source: https://github.com/TauCetiProject/TauCeti/tree/6a08df592dbe16c29dca320a9e3ee2425e573d66
Modules: InformationTheory/Coding/Bounds/Plotkin, InformationTheory/Hamming,
Algebra/BigOperators/Finset/OffDiagonal and Algebra/BigOperators/Finset/Fiber/Basic.
-/
module

public import LeapsInBounds.Statements.BinaryCode
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# The Plotkin bound for a finite code

Double-count the total Hamming distance over ordered pairs of codewords.
Each pair of distinct words contributes at least the minimum distance.
In each coordinate the number of ordered pairs that agree is the sum of
the squares of the letter multiplicities.
-/

public section

namespace LeapsInBounds.Proofs.BinaryCodePlotkin

open Finset
open scoped BigOperators

/-- A summand vanishing on the diagonal has the same sum over all ordered pairs. -/
theorem sum_offDiag_eq_sum_product {ι M : Type*} [AddCommMonoid M] (s : Finset ι)
    {f : ι × ι → M} (hf : ∀ a ∈ s, f (a, a) = 0) :
    ∑ p ∈ s.offDiag, f p = ∑ p ∈ s ×ˢ s, f p := by
  classical
  refine sum_subset_zero_on_sdiff (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun _ _ ↦ rfl
  · obtain ⟨h₁, h₂, -⟩ := mem_offDiag.1 hp
    exact mem_product.2 ⟨h₁, h₂⟩
  · rw [product_sdiff_offDiag, mem_diag] at hp
    obtain ⟨a, b⟩ := p
    obtain ⟨ha, rfl : a = b⟩ := hp
    exact hf a ha

private theorem sum_card_filter_nsmul_eq_sum_comp {ι κ M : Type*} [DecidableEq κ]
    [AddCommMonoid M] {s : Finset ι} {t : Finset κ} {g : ι → κ}
    (h : ∀ i ∈ s, g i ∈ t) (f : κ → M) :
    ∑ j ∈ t, #{i ∈ s | g i = j} • f j = ∑ i ∈ s, f (g i) := by
  simp_rw [← sum_const]
  exact sum_fiberwise_of_maps_to' h f

private theorem sum_sum_ite_eq_sum_card_filter_sq {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) {t : Finset κ} (h : ∀ x ∈ s, f x ∈ t) :
    ∑ x ∈ s, ∑ y ∈ s, (if f x = f y then 1 else 0) = ∑ a ∈ t, #{x ∈ s | f x = a} ^ 2 := by
  have hrow (x) (_ : x ∈ s) :
      ∑ y ∈ s, (if f x = f y then 1 else 0) = #{y ∈ s | f y = f x} := by
    rw [sum_boole, Nat.cast_id]
    exact congr_arg card (filter_congr fun _ _ ↦ eq_comm)
  rw [sum_congr rfl hrow]
  simpa only [nsmul_eq_mul, Nat.cast_id, sq] using
    (sum_card_filter_nsmul_eq_sum_comp h fun a ↦ #{y ∈ s | f y = a}).symm

private theorem card_filter_eq_add_hammingDist {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]
    (x y : ∀ i, β i) : #{i | x i = y i} + hammingDist x y = Fintype.card ι := by
  rw [hammingDist, ← card_univ]
  exact card_filter_add_card_filter_not _

/-- Count coordinate disagreements by subtracting squared letter multiplicities. -/
theorem sum_sum_hammingDist_add_sum_sum_sq {ι : Type*} {β : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (β i)] (C : Finset (∀ i, β i)) {A : ∀ i, Finset (β i)}
    (hA : ∀ x ∈ C, ∀ i, x i ∈ A i) :
    ∑ x ∈ C, ∑ y ∈ C, hammingDist x y + ∑ i, ∑ a ∈ A i, #{x ∈ C | x i = a} ^ 2 =
      Fintype.card ι * #C ^ 2 := by
  have hpair (x y : ∀ i, β i) :
      hammingDist x y + ∑ i, (if x i = y i then 1 else 0) = Fintype.card ι := by
    rw [sum_boole, Nat.cast_id, add_comm]
    exact card_filter_eq_add_hammingDist x y
  have hswap : ∑ i, ∑ x ∈ C, ∑ y ∈ C, (if x i = y i then 1 else 0) =
      ∑ x ∈ C, ∑ y ∈ C, ∑ i, (if x i = y i then 1 else 0 : ℕ) :=
    sum_comm_cycle.symm
  have hfib (i : ι) : ∑ x ∈ C, ∑ y ∈ C, (if x i = y i then 1 else 0) =
      ∑ a ∈ A i, #{x ∈ C | x i = a} ^ 2 :=
    sum_sum_ite_eq_sum_card_filter_sq C (fun x ↦ x i) fun x hx ↦ hA x hx i
  simp_rw [← hfib]
  rw [hswap, ← sum_add_distrib]
  simp_rw [← sum_add_distrib, hpair, sum_const, smul_eq_mul]
  ring

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **The Plotkin bound.** If the distinct words of a code `C` of length `n` over an alphabet of
`q` letters are at Hamming distance at least `d`, and `(q - 1) n < q d`, then
`|C| ≤ q d / (q d - (q - 1) n)`. -/
theorem card_le_plotkin (C : Finset (ι → α)) {d : ℕ}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (h : ((Fintype.card α : ℝ) - 1) * Fintype.card ι < Fintype.card α * d) :
    (#C : ℝ) ≤
      Fintype.card α * d / (Fintype.card α * d - (Fintype.card α - 1) * Fintype.card ι) := by
  set q : ℝ := (Fintype.card α : ℝ)
  set n : ℝ := (Fintype.card ι : ℝ)
  set c : ℝ := (#C : ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  -- The total distance `T` satisfies `c (c - 1) d ≤ T` and `q T ≤ (q - 1) n c²`.
  set T : ℕ := ∑ x ∈ C, ∑ y ∈ C, hammingDist x y with hT
  have hlow : c * (c - 1) * d ≤ T := by
    have hoff : #C.offDiag • d ≤ T :=
      calc #C.offDiag • d ≤ ∑ p ∈ C.offDiag, hammingDist p.1 p.2 :=
            card_nsmul_le_sum _ _ _ fun p hp ↦
              hd p.1 (mem_offDiag.1 hp).1 p.2 (mem_offDiag.1 hp).2.1 (mem_offDiag.1 hp).2.2
        _ = ∑ p ∈ C ×ˢ C, hammingDist p.1 p.2 :=
            sum_offDiag_eq_sum_product C fun _ _ ↦ hammingDist_self _
        _ = T := sum_product' ..
    calc c * (c - 1) * d = ((#C.offDiag • d : ℕ) : ℝ) := by
          push_cast [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), smul_eq_mul]
          ring
      _ ≤ T := by exact_mod_cast hoff
  have hcs (i : ι) : c ^ 2 ≤ q * ∑ a, (#{x ∈ C | x i = a} : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset α))
      (f := fun a ↦ (#{x ∈ C | x i = a} : ℝ))
    rwa [card_univ, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _] at this
  have hsum := sum_sum_hammingDist_add_sum_sum_sq C fun _ _ _ ↦ mem_univ _
  rw [← hT] at hsum
  have hsum' : (T : ℝ) + ∑ i, ∑ a, (#{x ∈ C | x i = a} : ℝ) ^ 2 = n * c ^ 2 := by
    simp only [n, c]
    exact_mod_cast hsum
  have hup : q * T ≤ (q - 1) * n * c ^ 2 := by
    have hcs' := sum_le_sum fun i (_ : i ∈ univ) ↦ hcs i
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hcs'
    have hqsum : q * T + q * ∑ i, ∑ a, (#{x ∈ C | x i = a} : ℝ) ^ 2 = q * (n * c ^ 2) := by
      rw [← mul_add, hsum']
    linarith
  have hden : 0 < q * d - (q - 1) * n := by linarith
  rw [le_div_iff₀ hden]
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  rcases hc0.eq_or_lt with hc | hc
  · rw [← hc, zero_mul]
    exact mul_nonneg hq (Nat.cast_nonneg _)
  · refine le_of_mul_le_mul_left ?_ hc
    calc c * (c * (q * d - (q - 1) * n))
        = q * (c * (c - 1) * d) + c * (q * d) - (q - 1) * n * c ^ 2 := by ring
      _ ≤ q * T + c * (q * d) - (q - 1) * n * c ^ 2 := by gcongr
      _ ≤ c * (q * d) := by linarith


/-- Eight is an upper bound for length-seven binary codes of minimum distance four. -/
theorem upper_7_4 : BinaryCode.UpperBound 7 4 8 := by
  intro C hC
  have h := card_le_plotkin C (d := 4) hC (by norm_num)
  norm_num at h
  exact_mod_cast h

end LeapsInBounds.Proofs.BinaryCodePlotkin
