module

public import LeapsInBounds.Statements.Zarankiewicz
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczEight

open Finset Zarankiewicz
open scoped BigOperators

private abbrev I := Fin 8

private def row (M : I → I → Bool) (r : I) := univ.filter fun c => M r c = true

private theorem sum_rows (M : I → I → Bool) : ∑ r, (row M r).card = ones M := by
  simp only [row, ones, card_filter, Fintype.sum_prod_type]

private theorem common_rows (M : I → I → Bool) (h : ¬ HasAllOnes 2 M)
    (p : Finset I) (hp : p.card = 2) :
    (univ.filter fun r => p ⊆ row M r).card ≤ 1 := by
  by_contra! hmany
  obtain ⟨rs, hrs, hsize⟩ := exists_subset_card_eq (show 2 ≤ (univ.filter fun r => p ⊆ row M r).card by omega)
  apply h
  refine ⟨rs, p, hsize, hp, ?_⟩
  intro r hr c hc
  exact (mem_filter.mp ((mem_filter.mp (hrs hr)).2 hc)).2

/-- Each pair of columns can occur in at most one row. -/
private theorem count_pairs (M : I → I → Bool) (h : ¬ HasAllOnes 2 M)
    (P : Finset (Finset I)) (hp : ∀ p ∈ P, p.card = 2) :
    ∑ r, (P.filter fun p => p ⊆ row M r).card ≤ P.card := by
  calc
    _ = ∑ p ∈ P, (univ.filter fun r => p ⊆ row M r).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _p ∈ P, 1 := sum_le_sum fun p hmem => common_rows M h p (hp p hmem)
    _ = _ := by simp

/-- A row of size d contains at least 2d - 3 pairs, after one column is removed. -/
private theorem row_cost (s : Finset I) (c : I) :
    2 * s.card ≤ (((univ.erase c).powersetCard 2).filter fun p => p ⊆ s).card
      + 3 + 2 * (if c ∈ s then 1 else 0) := by
  have heq : (((univ.erase c).powersetCard 2).filter fun p => p ⊆ s) =
      (s.erase c).powersetCard 2 := by
    ext p
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hs, hc⟩, hsub⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp (hs hx)).1, hsub hx⟩, hc⟩
    · rintro ⟨hs, hc⟩
      exact ⟨⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp (hs hx)).1, mem_univ x⟩, hc⟩,
        fun x hx => (mem_erase.mp (hs hx)).2⟩
  rw [heq, card_powersetCard]
  have hsize : (s.erase c).card ≤ 8 := (card_le_univ _).trans_eq (Fintype.card_fin 8)
  have tangent : ∀ d : Fin 9, 2 * d.val ≤ d.val.choose 2 + 3 := by decide
  have bound := tangent ⟨(s.erase c).card, by omega⟩
  change 2 * (s.erase c).card ≤ (s.erase c).card.choose 2 + 3 at bound
  by_cases hc : c ∈ s
  · have := card_erase_add_one hc
    simp only [hc, ↓reduceIte]
    omega
  · simpa [hc] using bound

private def degree (M : I → I → Bool) (c : I) := (univ.filter fun r => c ∈ row M r).card

private theorem min_degree (M : I → I → Bool) (h : ¬ HasAllOnes 2 M)
    (htotal : 25 ≤ ones M) (c : I) : 3 ≤ degree M c := by
  let P : Finset (Finset I) := (univ.erase c).powersetCard 2
  have capacity := count_pairs M h P fun p hp => (mem_powersetCard.mp hp).2
  have hcard : P.card = 21 := by
    simp [P, card_powersetCard, card_erase_of_mem]
    decide
  rw [hcard] at capacity
  have estimate : 2 * ones M ≤ (∑ r, (P.filter fun p => p ⊆ row M r).card) + 24 + 2 * degree M c := by
    calc
      _ = ∑ r, 2 * (row M r).card := by rw [← mul_sum, sum_rows]
      _ ≤ ∑ r, ((P.filter fun p => p ⊆ row M r).card + 3 + 2 * (if c ∈ row M r then 1 else 0)) :=
        sum_le_sum fun r _ => row_cost (row M r) c
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, degree, card_filter]
        rfl
  omega

private theorem other_row (M : I → I → Bool) (h : ¬ HasAllOnes 2 M)
    {r r₀ : I} (hne : r ≠ r₀) {P : Finset I} (hP : P ⊆ row M r₀) :
    (P.filter fun c => c ∈ row M r).card ≤ 1 := by
  by_contra! hmany
  obtain ⟨p, hp, hsize⟩ := exists_subset_card_eq
    (show 2 ≤ (P.filter fun c => c ∈ row M r).card by omega)
  apply h
  refine ⟨{r, r₀}, p, by simp [hne], hsize, ?_⟩
  intro i hi c hc
  have hmem := mem_filter.mp (hp hc)
  rcases mem_insert.mp hi with rfl | hi
  · exact (mem_filter.mp hmem.2).2
  · have := mem_singleton.mp hi
    subst i
    exact (mem_filter.mp (hP hmem.1)).2

/-- A rectangle-free 8 by 8 matrix has at most 24 ones. -/
public theorem upper : UpperBound 8 2 24 := by
  intro M h
  by_contra! htotal
  have heavy : ∃ r, 4 ≤ (row M r).card := by
    by_contra! small
    have cap : ∑ r, (row M r).card ≤ ∑ _ : I, 3 := sum_le_sum fun r _ => by have := small r; omega
    rw [sum_rows] at cap
    have : (∑ _ : I, 3) = 24 := by decide
    omega
  obtain ⟨r₀, hr⟩ := heavy
  obtain ⟨P, hP, hcard⟩ := exists_subset_card_eq hr
  have lower : 12 ≤ ∑ c ∈ P, degree M c := by
    calc
      12 = ∑ _c ∈ P, 3 := by simp [hcard]
      _ ≤ _ := sum_le_sum fun c _ => min_degree M h htotal c
  have upper : ∑ c ∈ P, degree M c ≤ 11 := by
    calc
      _ = ∑ r, (P.filter fun c => c ∈ row M r).card := by
        simp only [degree, card_filter]
        rw [sum_comm]
      _ ≤ ∑ r : I, ((if r = r₀ then 3 else 0) + 1) := by
        refine sum_le_sum fun r _ => ?_
        by_cases hr : r = r₀
        · simpa [hr, hcard] using card_le_card (filter_subset (fun c => c ∈ row M r) P)
        · simpa [hr] using other_row M h hr hP
      _ = 11 := by simp [sum_add_distrib]
  omega

end LeapsInBounds.Proofs.ZarankiewiczEight
