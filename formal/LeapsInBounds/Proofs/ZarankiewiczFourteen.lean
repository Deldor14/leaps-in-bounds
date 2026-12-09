module

public import LeapsInBounds.Proofs.ZarankiewiczThirteenPoints
public import LeapsInBounds.Proofs.ZarankiewiczPairs
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczFourteen

open Finset Zarankiewicz ZarankiewiczPairs
open scoped BigOperators

private abbrev I := Fin 14
private abbrev Blocks := I → Finset I

/-- Fourteen blocks on thirteen points, with no repeated pair, have at most 53 incidences. -/
public theorem packing_bound (U : Finset (Fin 14)) (hU : U.card = 13) (B : Fin 14 → Finset (Fin 14))
    (hsub : ∀ r, B r ⊆ U)
    (hfree : ∀ p : Finset (Fin 14), p.card = 2 → (univ.filter fun r => p ⊆ B r).card ≤ 1) :
    (∑ r, (B r).card) ≤ 53 :=
  ZarankiewiczThirteenPoints.packing_bound (by decide) (by decide) U hU B hsub hfree

private theorem min_degree (M : I → I → Bool) (h : ¬ HasAllOnes 2 M)
    (htotal : 57 ≤ ones M) (c : I) : 4 ≤ degree M c := by
  let B : Blocks := fun r => (row M r).erase c
  have cap := packing_bound (univ.erase c) (by simp [card_erase_of_mem]) B
    (fun r y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ y⟩) (by
      intro p hp
      refine le_trans (card_le_card ?_) (common_rows M h p hp)
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _, fun y hy => (mem_erase.mp ((mem_filter.mp hr).2 hy)).2⟩)
  have again (r : I) : (B r).card + (if c ∈ row M r then 1 else 0) = (row M r).card := by
    by_cases hr : c ∈ row M r
    · simpa [B, hr] using card_erase_add_one hr
    · simp [B, hr]
  have eq := sum_congr (s₁ := (univ : Finset I)) rfl (fun r _ => again r)
  rw [sum_add_distrib, ← card_filter, sum_rows] at eq
  have total_le : ones M ≤ 53 + degree M c :=
    eq.symm.trans_le (Nat.add_le_add_right cap _)
  omega

/-- Fourteen rows and columns forbid a 57th entry unless a rectangle is present. -/
public theorem upper : UpperBound 14 2 56 := by
  intro M h
  by_contra! htotal
  have heavy : ∃ r, 5 ≤ (row M r).card := by
    by_contra! small
    have cap : ∑ r, (row M r).card ≤ ∑ _ : I, 4 :=
      sum_le_sum fun r _ => by have := small r; omega
    rw [sum_rows] at cap
    have : (∑ _ : I, 4) = 56 := by decide
    omega
  obtain ⟨r₀, hr⟩ := heavy
  obtain ⟨P, hP, hcard⟩ := exists_subset_card_eq hr
  have lower : 20 ≤ ∑ c ∈ P, degree M c := by
    calc
      20 = ∑ _c ∈ P, 4 := by simp [hcard]
      _ ≤ _ := sum_le_sum fun c _ => min_degree M h htotal c
  have upper := neighborhood_capacity M h hP
  rw [hcard] at upper
  omega

end LeapsInBounds.Proofs.ZarankiewiczFourteen
