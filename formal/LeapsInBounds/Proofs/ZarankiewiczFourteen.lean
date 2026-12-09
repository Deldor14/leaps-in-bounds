module

public import LeapsInBounds.Proofs.ZarankiewiczPairs
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczFourteen

open Finset Zarankiewicz ZarankiewiczPairs
open scoped BigOperators

private abbrev I := Fin 14
private abbrev Blocks := I → Finset I

private def multiplicity (B : Blocks) (p : Finset I) := (univ.filter fun r => p ⊆ B r).card

private theorem pair_incidence (U : Finset I) (B : Blocks) (hsub : ∀ r, B r ⊆ U) :
    (∑ r, (B r).card.choose 2) = ∑ p ∈ U.powersetCard 2, multiplicity B p := by
  have restrict (r : I) : ((U.powersetCard 2).filter fun p => p ⊆ B r) = (B r).powersetCard 2 := by
    ext p
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hsub r), h.2⟩, h.1⟩⟩
  calc
    _ = ∑ r, ((U.powersetCard 2).filter fun p => p ⊆ B r).card := by simp only [restrict, card_powersetCard]
    _ = _ := by simp only [multiplicity, card_filter]; rw [sum_comm]

/-- At the pair-counting limit every pair is used and all blocks have size three or four. -/
private theorem equality_case (U : Finset I) (hU : U.card = 13) (B : Blocks)
    (hsub : ∀ r, B r ⊆ U) (hfree : ∀ p : Finset I, p.card = 2 → multiplicity B p ≤ 1)
    (hedges : 54 ≤ ∑ r, (B r).card) :
    (∑ r, (B r).card) = 54 ∧ (∀ r, (B r).card = 3 ∨ (B r).card = 4) ∧
      (∀ p ∈ U.powersetCard 2, multiplicity B p = 1) := by
  have hdeg (r : I) : (B r).card ≤ 13 := (card_le_card (hsub r)).trans_eq hU
  have tab : ∀ d : Fin 14, 3 * d.val ≤ d.val.choose 2 + 6 ∧
      (3 * d.val = d.val.choose 2 + 6 → d.val = 3 ∨ d.val = 4) := by decide
  have hr (r : I) : 3 * (B r).card ≤ (B r).card.choose 2 + 6 :=
    (tab ⟨(B r).card, Nat.lt_succ_of_le (hdeg r)⟩).1
  have ha := sum_le_sum (s := (univ : Finset I)) (fun r _ => hr r)
  have hc := sum_le_sum (s := U.powersetCard 2) (fun p hp => hfree p (mem_powersetCard.mp hp).2)
  have hcols : (∑ _p ∈ U.powersetCard 2, 1) = 78 := by simp [hU]; decide
  have hrows : (∑ _r : I, 6) = 84 := by decide
  have hsum : (∑ r, (B r).card.choose 2) = 78 := by
    rw [← mul_sum, sum_add_distrib, hrows] at ha
    rw [hcols, ← pair_incidence U B hsub] at hc
    omega
  have top : 3 * (∑ r, (B r).card) ≤ 78 + 84 := by
    simpa only [← mul_sum, sum_add_distrib, hrows, hsum] using ha
  have edge_eq : (∑ r, (B r).card) = 54 := by omega
  have heq : (∑ r, 3 * (B r).card) = ∑ r, ((B r).card.choose 2 + 6) := by
    rw [← mul_sum, sum_add_distrib, hrows, hsum, edge_eq]
    decide
  refine ⟨edge_eq, ?_, ?_⟩
  · intro r
    exact (tab ⟨(B r).card, Nat.lt_succ_of_le (hdeg r)⟩).2
      ((sum_eq_sum_iff_of_le fun r _ => hr r).1 heq r (mem_univ r))
  · apply (sum_eq_sum_iff_of_le fun p hp => hfree p (mem_powersetCard.mp hp).2).1
    rw [← pair_incidence U B hsub, hsum, hcols]

/-- In a packing that covers every pair, each point meets all other points exactly once. -/
private theorem point_load (U : Finset I) (hU : U.card = 13) (B : Blocks)
    (hsub : ∀ r, B r ⊆ U) (covers : ∀ p ∈ U.powersetCard 2, multiplicity B p = 1)
    (x : I) (hx : x ∈ U) :
    (∑ r, if x ∈ B r then (B r).card - 1 else 0) = 12 := by
  have restrict (r : I) :
      ((U.erase x).filter fun y => ({x, y} : Finset I) ⊆ B r) =
        if x ∈ B r then (B r).erase x else ∅ := by
    ext y
    by_cases hr : x ∈ B r
    · simp only [hr, ↓reduceIte, mem_filter, mem_erase, insert_subset_iff, singleton_subset_iff,
        true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub r h.2⟩, h.2⟩⟩
    · simp [hr, insert_subset_iff]
  calc
    _ = ∑ r, ((U.erase x).filter fun y => ({x, y} : Finset I) ⊆ B r).card := by
      refine sum_congr rfl fun r _ => ?_
      rw [restrict]
      split_ifs with hr <;> simp [*, card_erase_of_mem]
    _ = ∑ y ∈ U.erase x, multiplicity B {x,y} := by
      simp only [multiplicity, card_filter]
      rw [sum_comm]
    _ = ∑ _y ∈ U.erase x, 1 := by
      refine sum_congr rfl fun y hy => covers _ (mem_powersetCard.mpr ⟨?_, ?_⟩)
      · exact insert_subset hx (singleton_subset_iff.mpr (mem_erase.mp hy).2)
      · simp [(mem_erase.mp hy).1.symm]
    _ = 12 := by simp [hx, card_erase_of_mem, hU]

/-- A packing on thirteen points with fourteen blocks has at most 53 incidences. -/
public theorem packing_bound (U : Finset (Fin 14)) (hU : U.card = 13) (B : Fin 14 → Finset (Fin 14))
    (hsub : ∀ r, B r ⊆ U)
    (hfree : ∀ p : Finset (Fin 14), p.card = 2 → (univ.filter fun r => p ⊆ B r).card ≤ 1) :
    (∑ r, (B r).card) ≤ 53 := by
  by_contra! hmany
  obtain ⟨hedges, hsizes, covers⟩ := equality_case U hU B hsub hfree hmany
  let small : Finset I := univ.filter fun r => (B r).card = 3
  have hs : small.card = 2 := by
    have row_eq (r : I) : (B r).card + (if (B r).card = 3 then 1 else 0) = 4 := by
      rcases hsizes r with h | h <;> simp [h]
    have eq := sum_congr (s₁ := (univ : Finset I)) rfl (fun r _ => row_eq r)
    rw [sum_add_distrib, hedges, ← card_filter] at eq
    have : (∑ _ : I, 4) = 56 := by decide
    change 54 + small.card = _ at eq
    omega
  obtain ⟨r₀, hr₀⟩ := card_pos.mp (show 0 < small.card by omega)
  have size₀ : (B r₀).card = 3 := (mem_filter.mp hr₀).2
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (B r₀).card by omega)
  let marked := small.filter fun r => x ∈ B r
  have upper : marked.card ≤ 2 := (card_le_card (filter_subset _ _)).trans_eq hs
  have lower : 1 ≤ marked.card := card_pos.mpr ⟨r₀, mem_filter.mpr ⟨hr₀,hx⟩⟩
  have hload := point_load U hU B hsub covers x (hsub r₀ hx)
  have row_eq (r : I) :
      (if x ∈ B r then (B r).card - 1 else 0) + (if r ∈ marked then 1 else 0) =
        3 * (if x ∈ B r then 1 else 0) := by
    rcases hsizes r with h | h <;> by_cases hr : x ∈ B r <;> simp [marked, small, h, hr]
  have eq := sum_congr (s₁ := (univ : Finset I)) rfl (fun r _ => row_eq r)
  rw [sum_add_distrib, hload, ← mul_sum] at eq
  have hmarked : (∑ r : I, if r ∈ marked then 1 else 0) = marked.card := by simp
  rw [hmarked] at eq
  omega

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
