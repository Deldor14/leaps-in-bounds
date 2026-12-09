module

public import LeapsInBounds.Statements.Zarankiewicz
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczPairs

open Finset Zarankiewicz
open scoped BigOperators

variable {n : ℕ}

@[expose] public def row (M : Fin n → Fin n → Bool) (r : Fin n) := univ.filter fun c => M r c = true

public theorem sum_rows (M : Fin n → Fin n → Bool) : ∑ r, (row M r).card = ones M := by
  simp only [row, ones, card_filter, Fintype.sum_prod_type]

public theorem common_rows (M : Fin n → Fin n → Bool) (h : ¬ HasAllOnes 2 M)
    (p : Finset (Fin n)) (hp : p.card = 2) :
    (univ.filter fun r => p ⊆ row M r).card ≤ 1 := by
  by_contra! hmany
  obtain ⟨rs, hrs, hsize⟩ := exists_subset_card_eq (show 2 ≤ (univ.filter fun r => p ⊆ row M r).card by omega)
  apply h
  refine ⟨rs, p, hsize, hp, ?_⟩
  intro r hr c hc
  exact (mem_filter.mp ((mem_filter.mp (hrs hr)).2 hc)).2

/-- Each pair of columns can occur in at most one row. -/
public theorem count_pairs (M : Fin n → Fin n → Bool) (h : ¬ HasAllOnes 2 M)
    (P : Finset (Finset (Fin n))) (hp : ∀ p ∈ P, p.card = 2) :
    ∑ r, (P.filter fun p => p ⊆ row M r).card ≤ P.card := by
  calc
    _ = ∑ p ∈ P, (univ.filter fun r => p ⊆ row M r).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _p ∈ P, 1 := sum_le_sum fun p hmem => common_rows M h p (hp p hmem)
    _ = _ := by simp

@[expose] public def degree (M : Fin n → Fin n → Bool) (c : Fin n) := (univ.filter fun r => c ∈ row M r).card

public theorem other_row (M : Fin n → Fin n → Bool) (h : ¬ HasAllOnes 2 M)
    {r r₀ : Fin n} (hne : r ≠ r₀) {P : Finset (Fin n)} (hP : P ⊆ row M r₀) :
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

/-- The selected columns of a row have at most one incidence in each other row. -/
public theorem neighborhood_capacity (M : Fin n → Fin n → Bool) (h : ¬ HasAllOnes 2 M)
    {r₀ : Fin n} {P : Finset (Fin n)} (hP : P ⊆ row M r₀) :
    ∑ c ∈ P, degree M c ≤ P.card + (n - 1) := by
  calc
    _ = ∑ r, (P.filter fun c => c ∈ row M r).card := by
      simp only [degree, card_filter]
      rw [sum_comm]
    _ ≤ ∑ r : Fin n, if r = r₀ then P.card else 1 := by
      refine sum_le_sum fun r _ => ?_
      by_cases hr : r = r₀
      · simpa [hr] using card_le_card (filter_subset (fun c => c ∈ row M r) P)
      · simpa [hr] using other_row M h hr hP
    _ = _ := by
      rw [← sum_erase_add univ _ (mem_univ r₀)]
      have rest : (∑ r ∈ univ.erase r₀, if r = r₀ then P.card else 1) =
          ∑ _r ∈ univ.erase r₀, 1 := sum_congr rfl fun r hr => by simp [(mem_erase.mp hr).1]
      rw [rest]
      simp [card_erase_of_mem, Nat.add_comm]

end LeapsInBounds.Proofs.ZarankiewiczPairs
