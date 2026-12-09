module

public import LeapsInBounds.Proofs.ZarankiewiczPairs
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczThirteenPoints

open Finset Zarankiewicz ZarankiewiczPairs
open scoped BigOperators

variable {m n : ℕ}

private def multiplicity (B : Fin m → Finset (Fin n)) (p : Finset (Fin n)) := (univ.filter fun r => p ⊆ B r).card

private theorem pair_incidence (U : Finset (Fin n)) (B : Fin m → Finset (Fin n)) (hsub : ∀ r, B r ⊆ U) :
    (∑ r, (B r).card.choose 2) = ∑ p ∈ U.powersetCard 2, multiplicity B p := by
  have restrict (r : Fin m) : ((U.powersetCard 2).filter fun p => p ⊆ B r) = (B r).powersetCard 2 := by
    ext p
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hsub r), h.2⟩, h.1⟩⟩
  calc
    _ = ∑ r, ((U.powersetCard 2).filter fun p => p ⊆ B r).card := by simp only [restrict, card_powersetCard]
    _ = _ := by simp only [multiplicity, card_filter]; rw [sum_comm]

/-- At the pair-counting limit every pair is used and all blocks have size three or four. -/
private theorem equality_case (U : Finset (Fin n)) (hU : U.card = 13) (B : Fin m → Finset (Fin n))
    (hsub : ∀ r, B r ⊆ U) (hfree : ∀ p : Finset (Fin n), p.card = 2 → multiplicity B p ≤ 1)
    (hedges : 26 + 2 * m ≤ ∑ r, (B r).card) :
    (∑ r, (B r).card) = 26 + 2 * m ∧ (∀ r, (B r).card = 3 ∨ (B r).card = 4) ∧
      (∀ p ∈ U.powersetCard 2, multiplicity B p = 1) := by
  have hdeg (r : Fin m) : (B r).card ≤ 13 := (card_le_card (hsub r)).trans_eq hU
  have tab : ∀ d : Fin 14, 3 * d.val ≤ d.val.choose 2 + 6 ∧
      (3 * d.val = d.val.choose 2 + 6 → d.val = 3 ∨ d.val = 4) := by decide
  have hr (r : Fin m) : 3 * (B r).card ≤ (B r).card.choose 2 + 6 :=
    (tab ⟨(B r).card, Nat.lt_succ_of_le (hdeg r)⟩).1
  have ha := sum_le_sum (s := (univ : Finset (Fin m))) (fun r _ => hr r)
  have hc := sum_le_sum (s := U.powersetCard 2) (fun p hp => hfree p (mem_powersetCard.mp hp).2)
  have hcols : (∑ _p ∈ U.powersetCard 2, 1) = 78 := by simp [hU]; decide
  have hrows : (∑ _r : Fin m, 6) = 6 * m := by simp [Nat.mul_comm]
  have hsum : (∑ r, (B r).card.choose 2) = 78 := by
    rw [← mul_sum, sum_add_distrib, hrows] at ha
    rw [hcols, ← pair_incidence U B hsub] at hc
    omega
  have top : 3 * (∑ r, (B r).card) ≤ 78 + 6 * m := by
    simpa only [← mul_sum, sum_add_distrib, hrows, hsum] using ha
  have edge_eq : (∑ r, (B r).card) = 26 + 2 * m := by omega
  have heq : (∑ r, 3 * (B r).card) = ∑ r, ((B r).card.choose 2 + 6) := by
    rw [← mul_sum, sum_add_distrib, hrows, hsum, edge_eq]
    omega
  refine ⟨edge_eq, ?_, ?_⟩
  · intro r
    exact (tab ⟨(B r).card, Nat.lt_succ_of_le (hdeg r)⟩).2
      ((sum_eq_sum_iff_of_le fun r _ => hr r).1 heq r (mem_univ r))
  · apply (sum_eq_sum_iff_of_le fun p hp => hfree p (mem_powersetCard.mp hp).2).1
    rw [← pair_incidence U B hsub, hsum, hcols]

/-- In a packing that covers every pair, each point meets all other points exactly once. -/
private theorem point_load (U : Finset (Fin n)) (hU : U.card = 13) (B : Fin m → Finset (Fin n))
    (hsub : ∀ r, B r ⊆ U) (covers : ∀ p ∈ U.powersetCard 2, multiplicity B p = 1)
    (x : Fin n) (hx : x ∈ U) :
    (∑ r, if x ∈ B r then (B r).card - 1 else 0) = 12 := by
  have restrict (r : Fin m) :
      ((U.erase x).filter fun y => ({x, y} : Finset (Fin n)) ⊆ B r) =
        if x ∈ B r then (B r).erase x else ∅ := by
    ext y
    by_cases hr : x ∈ B r
    · simp only [hr, ↓reduceIte, mem_filter, mem_erase, insert_subset_iff, singleton_subset_iff,
        true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub r h.2⟩, h.2⟩⟩
    · simp [hr, insert_subset_iff]
  calc
    _ = ∑ r, ((U.erase x).filter fun y => ({x, y} : Finset (Fin n)) ⊆ B r).card := by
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

private theorem intersect_le_one (B : Fin m → Finset (Fin n))
    (hfree : ∀ p : Finset (Fin n), p.card = 2 → multiplicity B p ≤ 1)
    {r t : Fin m} (hne : r ≠ t) :
    ((B t).filter fun x => x ∈ B r).card ≤ 1 := by
  by_contra! hmany
  obtain ⟨p, hp, hs⟩ := exists_subset_card_eq
    (show 2 ≤ ((B t).filter fun x => x ∈ B r).card by omega)
  have both : ({r,t} : Finset (Fin m)) ⊆ univ.filter (fun i => p ⊆ B i) := by
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · exact mem_filter.mpr ⟨mem_univ _, fun x hx => (mem_filter.mp (hp hx)).2⟩
    · exact mem_filter.mpr ⟨mem_univ _, fun x hx => (mem_filter.mp (hp hx)).1⟩
  have two : 2 ≤ multiplicity B p := by simpa [multiplicity, hne] using card_le_card both
  have := hfree p hs
  omega

/-- With fourteen to sixteen blocks on thirteen points, the elementary pair bound
is strict. At equality the triples form a nonempty family of size at most six.
Each of their points must lie on at least three triples. A fixed triple would
therefore need six other triples, since no other triple can meet it twice. -/
public theorem packing_bound {m n : ℕ} (hm : 14 ≤ m) (hm' : m ≤ 16)
    (U : Finset (Fin n)) (hU : U.card = 13) (B : Fin m → Finset (Fin n))
    (hsub : ∀ r, B r ⊆ U)
    (hfree : ∀ p : Finset (Fin n), p.card = 2 → (univ.filter fun r => p ⊆ B r).card ≤ 1) :
    (∑ r, (B r).card) ≤ 25 + 2 * m := by
  by_contra! hmany
  obtain ⟨hedges, hsizes, covers⟩ := equality_case U hU B hsub hfree (by omega)
  let small := univ.filter fun r => (B r).card = 3
  have number : small.card + 26 = 2 * m := by
    have row_eq (r : Fin m) : (B r).card + (if (B r).card = 3 then 1 else 0) = 4 := by
      rcases hsizes r with h | h <;> simp [h]
    have eq := sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun r _ => row_eq r)
    rw [sum_add_distrib, hedges, ← card_filter] at eq
    have four : (∑ _ : Fin m, 4) = 4 * m := by simp [Nat.mul_comm]
    change 26 + 2 * m + small.card = _ at eq
    omega
  obtain ⟨r₀, hr₀⟩ := card_pos.mp (show 0 < small.card by omega)
  have size₀ : (B r₀).card = 3 := (mem_filter.mp hr₀).2
  have point (x : Fin n) (hx : x ∈ B r₀) :
      3 ≤ (small.filter fun r => x ∈ B r).card := by
    let marked := small.filter fun r => x ∈ B r
    have lower : 1 ≤ marked.card := card_pos.mpr ⟨r₀, mem_filter.mpr ⟨hr₀,hx⟩⟩
    have load := point_load U hU B hsub covers x (hsub r₀ hx)
    have row_eq (r : Fin m) :
        (if x ∈ B r then (B r).card - 1 else 0) + (if r ∈ marked then 1 else 0) =
          3 * (if x ∈ B r then 1 else 0) := by
      rcases hsizes r with h | h <;> by_cases hr : x ∈ B r <;> simp [marked, small, h, hr]
    have eq := sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun r _ => row_eq r)
    rw [sum_add_distrib, load, ← mul_sum] at eq
    have hmarked : (∑ r : Fin m, if r ∈ marked then 1 else 0) = marked.card := by simp
    rw [hmarked] at eq
    change 3 ≤ marked.card
    omega
  have low : 9 ≤ ∑ x ∈ B r₀, (small.filter fun r => x ∈ B r).card := by
    calc
      9 = ∑ _x ∈ B r₀, 3 := by simp [size₀]
      _ ≤ _ := sum_le_sum point
  have high : (∑ x ∈ B r₀, (small.filter fun r => x ∈ B r).card) ≤ 2 + small.card := by
    calc
      _ = ∑ r ∈ small, ((B r₀).filter fun x => x ∈ B r).card := by simp only [card_filter]; rw [sum_comm]
      _ ≤ ∑ r ∈ small, ((if r = r₀ then 2 else 0) + 1) := by
        refine sum_le_sum fun r _ => ?_
        by_cases hr : r = r₀
        · simp [hr, size₀]
        · simpa [hr] using intersect_le_one B hfree hr
      _ = _ := by simp [sum_add_distrib, hr₀]
  omega

end LeapsInBounds.Proofs.ZarankiewiczThirteenPoints
