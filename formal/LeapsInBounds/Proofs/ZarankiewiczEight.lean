module

public import LeapsInBounds.Proofs.ZarankiewiczPairs
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczEight

open Finset Zarankiewicz ZarankiewiczPairs
open scoped BigOperators

private abbrev I := Fin 8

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
  have upper := neighborhood_capacity M h hP
  rw [hcard] at upper
  omega

end LeapsInBounds.Proofs.ZarankiewiczEight
