module

public import LeapsInBounds.Statements.BinaryCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-! A weighted sphere bound for binary distance-six codes. After puncturing,
give weights five at distances zero and one and one at distances two and
three. In at most 16 remaining coordinates, no word receives weight
greater than five. -/
namespace LeapsInBounds.Proofs.BinaryCodeSixteenSix

open Finset
open scoped symmDiff

private abbrev Mask (n : ℕ) := Finset (Fin n)

private def support {n : ℕ} (x : Fin (n + 1) → Fin 2) : Mask n := univ.filter fun i => x i.succ ≠ 0

private def weight (k : ℕ) : ℕ := if k ≤ 1 then 5 else if k ≤ 3 then 1 else 0

private theorem puncture {n : ℕ} (x y : Fin (n + 1) → Fin 2) :
    hammingDist x y ≤ 1 + (support x ∆ support y).card := by
  unfold hammingDist
  rw [Fin.card_filter_univ_succ']
  apply Nat.add_le_add
  · split <;> decide
  · apply card_le_card
    intro i hi
    have hne := (mem_filter.mp hi).2
    simp only [mem_symmDiff, support, mem_filter, mem_univ, true_and, ne_eq, not_not]
    generalize x i.succ = a at hne ⊢
    generalize y i.succ = b at hne ⊢
    fin_cases a <;> fin_cases b <;> simp_all

private theorem distance_budget {n : ℕ} (s t : Mask n) :
    (s ∆ t).card + 2 * (s ∩ t).card ≤ s.card + t.card := by
  have hu := card_union_le (s \ t) (t \ s)
  have hs := card_sdiff_add_card_inter s t
  have ht := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at ht
  rw [Finset.symmDiff_def]
  omega

private theorem local_bound {n : ℕ} (hn : n ≤ 16) {α : Type*} [DecidableEq α]
    (C : Finset α) (mask : α → Mask n)
    (sep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      5 + 2 * (mask x ∩ mask y).card ≤ (mask x).card + (mask y).card) :
    ∑ x ∈ C, weight (mask x).card ≤ 5 := by
  let nearby := C.filter fun x => (mask x).card ≤ 3
  have restrict : ∑ x ∈ C, weight (mask x).card = ∑ x ∈ nearby, weight (mask x).card := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx hn
    have h : ¬ (mask x).card ≤ 3 := fun e => hn (mem_filter.mpr ⟨hx, e⟩)
    simp [weight, h, show ¬ (mask x).card ≤ 1 by omega]
  rw [restrict]
  by_cases close : ∃ x ∈ nearby, (mask x).card ≤ 1
  · obtain ⟨x, hx, hx1⟩ := close
    rw [sum_eq_single x]
    · simp [weight, hx1]
    · intro y hy hyx
      have h := sep y (mem_filter.mp hy).1 x (mem_filter.mp hx).1 hyx
      have := (mem_filter.mp hy).2
      omega
    · simp [hx]
  · have size (x) (hx : x ∈ nearby) : 2 ≤ (mask x).card ∧ (mask x).card ≤ 3 :=
      ⟨by have h : ¬ (mask x).card ≤ 1 := fun e => close ⟨x, hx, e⟩; omega,
       (mem_filter.mp hx).2⟩
    have disj : (nearby : Set α).PairwiseDisjoint mask := by
      intro x hx y hy hxy
      have h := sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
      have sx := size x hx
      have sy := size y hy
      apply disjoint_iff_inter_eq_empty.mpr
      apply card_eq_zero.mp
      omega
    have used : ∑ x ∈ nearby, (mask x).card ≤ n := by
      rw [← card_biUnion disj]
      simpa using card_le_univ (nearby.biUnion mask)
    have pairs : (nearby.filter fun x => (mask x).card = 2).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx, h2x⟩ := mem_filter.mp hx
      obtain ⟨hy, h2y⟩ := mem_filter.mp hy
      by_contra hxy
      have := sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
      omega
    have count := sum_le_sum (s := nearby) (fun x hx =>
      (show 3 ≤ (mask x).card + (if (mask x).card = 2 then 1 else 0) by
        have := size x hx; split <;> omega))
    simp only [sum_const, nsmul_eq_mul, sum_add_distrib, sum_boole, Nat.cast_id] at count
    rw [sum_const_nat (m := 1) (fun x hx => by
      have h := size x hx
      simp [weight, show ¬ (mask x).card ≤ 1 by omega, h.2])]
    omega

private theorem total_weight {n : ℕ} (hn : n ≤ 16) (s : Mask n) :
    ∑ v : Mask n, weight (s ∆ v).card = 5 * (1 + n) + n.choose 2 + n.choose 3 := by
  let e : Equiv.Perm (Mask n) := (symmDiff_right_involutive s).toPerm _
  change ∑ v : Mask n, (fun t : Mask n => weight t.card) (e v) = _
  rw [Equiv.sum_comp e (fun t : Mask n => weight t.card)]
  have grouped := sum_fiberwise_of_maps_to (s := (univ : Finset (Mask n))) (t := range 17)
    (g := fun t : Mask n => t.card) (fun t _ => mem_range.mpr (by
      have h : t.card ≤ n := by simpa using card_le_univ t
      omega)) (fun t : Mask n => weight t.card)
  rw [← grouped]
  have shell (k : ℕ) : ∑ t ∈ (univ : Finset (Mask n)).filter (fun t => t.card = k), weight t.card =
      n.choose k * weight k := by
    rw [sum_const_nat (fun t ht => congrArg weight (mem_filter.mp ht).2)]
    have h : (univ : Finset (Mask n)).filter (fun t => t.card = k) = (univ : Mask n).powersetCard k := by
      ext t; simp
    rw [h, card_powersetCard]; simp
  simp_rw [shell]
  have truncate : ∑ k ∈ range 4, n.choose k * weight k =
      ∑ k ∈ range 17, n.choose k * weight k := by
    apply sum_subset (by decide : range 4 ⊆ range 17)
    intro k _ hk
    have h : 4 ≤ k := by simpa using hk
    simp [weight, show ¬ k ≤ 1 by omega, show ¬ k ≤ 3 by omega]
  rw [← truncate]
  simp [sum_range_succ, weight]
  ring

/-- Weighted packing after puncturing one coordinate. Six disjoint error
supports of sizes two or three, at most one of size two, need 17 coordinates. -/
public theorem weighted_packing {n : ℕ} (hn : n ≤ 16) (C : Finset (Fin (n + 1) → Fin 2))
    (hC : BinaryCode.IsCode 6 C) :
    C.card * (5 * (1 + n) + n.choose 2 + n.choose 3) ≤ 2 ^ n * 5 := by
  have cap (v : Mask n) : ∑ x ∈ C, weight (support x ∆ v).card ≤ 5 := by
    apply local_bound hn
    intro x hx y hy hxy
    have h := (hC x hx y hy hxy).trans (puncture x y)
    have b := distance_budget (support x ∆ v) (support y ∆ v)
    rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot] at b
    omega
  have h := sum_le_sum (s := (univ : Finset (Mask n))) (fun v _ => cap v)
  rw [sum_comm] at h
  simpa only [total_weight hn, sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset,
    Fintype.card_fin, Nat.cast_id] using h

public theorem upper : BinaryCode.UpperBound 16 6 256 := by
  intro C hC
  have h := weighted_packing (n := 15) (by decide) C hC
  change C.card * 640 ≤ 32768 * 5 at h
  omega

public theorem upper_17 : BinaryCode.UpperBound 17 6 428 := by
  intro C hC
  have h := weighted_packing (n := 16) (by decide) C hC
  change C.card * 765 ≤ 65536 * 5 at h
  omega

end LeapsInBounds.Proofs.BinaryCodeSixteenSix
