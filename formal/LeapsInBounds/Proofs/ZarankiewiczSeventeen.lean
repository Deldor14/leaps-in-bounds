module

public import LeapsInBounds.Proofs.ZarankiewiczSixteen
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczSeventeen

open Finset Zarankiewicz ZarankiewiczPairs ZarankiewiczDeletion
open scoped BigOperators

private abbrev R := Fin 16
private abbrev C := Fin 17
private abbrev Blocks := R → Finset C
private def neighbors (B : Blocks) (c : C) := univ.filter fun r => c ∈ B r
private def linear (B : Blocks) := ∀ i j, i ≠ j → ((B i).filter fun c => c ∈ B j).card ≤ 1

private theorem incidence (B : Blocks) (X : Finset R) (Y : Finset C) :
    (∑ i ∈ X, (Y.filter fun c => c ∈ B i).card) =
      ∑ c ∈ Y, (X.filter fun i => c ∈ B i).card := by simp only [card_filter]; rw [sum_comm]

private theorem all_entries (B : Blocks) :
    (∑ i, (B i).card) = ∑ c, (neighbors B c).card := by
  simpa [neighbors] using incidence B univ univ

private theorem common (B : Blocks) (h : linear B) {p : Finset C} (hp : p.card = 2) :
    (univ.filter fun r => p ⊆ B r).card ≤ 1 := by
  by_contra! hbig
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp hbig
  have sub : p ⊆ (B i).filter (fun c => c ∈ B j) :=
    fun c hc => mem_filter.mpr ⟨(mem_filter.mp hi).2 hc,(mem_filter.mp hj).2 hc⟩
  have := (card_le_card sub).trans (h i j hn)
  omega

private theorem row_star (B : Blocks) (h : linear B) (i : R) :
    ∑ c ∈ B i, (neighbors B c).card ≤ (B i).card + 15 := by
  calc
    _ = ∑ j : R, ((B i).filter fun c => c ∈ B j).card := (incidence B univ (B i)).symm
    _ ≤ ∑ j : R, ((if j = i then (B i).card else 0) + (if j = i then 0 else 1)) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using h i j (Ne.symm hj)
    _ = _ := by
      have rest : (∑ j : R, if j = i then 0 else 1) = 15 := by
        calc
          _ = ∑ j : R, if j ≠ i then 1 else 0 := sum_congr rfl fun j _ => by by_cases hj : j = i <;> simp [hj]
          _ = (univ.filter fun j : R => j ≠ i).card := (card_filter _ _).symm
          _ = 15 := by simp [filter_ne', card_erase_of_mem]
      simp [sum_add_distrib, rest]

private theorem column_max (B : Blocks) (h : linear B) (big : 71 ≤ ∑ i, (B i).card)
    (rows : ∀ i, (B i).card ≤ 5) (j : C) : (neighbors B j).card ≤ 6 := by
  let N := neighbors B j
  have inner : (∑ i ∈ N, (B i).card) ≤ N.card + 16 := by
    calc
      _ = ∑ c : C, (N.filter fun i => c ∈ B i).card := by simpa using incidence B N univ
      _ ≤ ∑ c : C, if c = j then N.card else 1 := by
        refine sum_le_sum fun c _ => ?_
        by_cases hc : c = j
        · simpa [hc] using card_le_card (filter_subset (fun i => c ∈ B i) N)
        · simp only [hc, ↓reduceIte]
          refine le_trans (card_le_card ?_) (common B h (p := {c,j}) (by simp [hc]))
          intro r hr
          obtain ⟨hrN, hrc⟩ := mem_filter.mp hr
          exact mem_filter.mpr ⟨mem_univ _, insert_subset hrc (singleton_subset_iff.mpr (mem_filter.mp hrN).2)⟩
      _ = _ := by
        rw [← sum_erase_add univ _ (mem_univ j)]
        have rest : (∑ c ∈ univ.erase j, if c = j then N.card else 1) = ∑ _c ∈ univ.erase j, 1 :=
          sum_congr rfl fun c hc => by simp [(mem_erase.mp hc).1]
        rw [rest]
        simp [card_erase_of_mem,Nat.add_comm]
  have outside : ∑ i ∈ univ \ N, (B i).card ≤ (16-N.card)*5 := by
    calc
      _ ≤ ∑ _i ∈ univ \ N, 5 := sum_le_sum fun i _ => rows i
      _ = _ := by simp [card_sdiff_of_subset]
  have whole : 71 ≤ (16-N.card)*5 + (N.card+16) := calc
    _ ≤ ∑ i, (B i).card := big
    _ = _ := (sum_sdiff (f := fun i => (B i).card) (subset_univ N)).symm
    _ ≤ _ := Nat.add_le_add outside inner
  have cap : N.card ≤ 16 := (card_le_univ N).trans_eq (Fintype.card_fin 16)
  change N.card ≤ 6
  omega

/-- All neighbors of selected columns lie in X, and pairs of columns cannot
repeat a row. The excess over one incidence per available row is bounded
by the number of column pairs. -/
private theorem footprint (B : Blocks) (h : linear B) (X : Finset R) (Y : Finset C)
    (covered : ∀ c ∈ Y, neighbors B c ⊆ X) :
    (∑ c ∈ Y, (neighbors B c).card) ≤ X.card + Y.card.choose 2 := by
  let S (i : R) := Y.filter fun c => c ∈ B i
  have pairs : (∑ i, (S i).card.choose 2) ≤ Y.card.choose 2 := by
    let P := Y.powersetCard 2
    have restrict (i : R) : (P.filter fun p => p ⊆ B i) = (S i).powersetCard 2 := by
      ext p
      simp only [P,S,mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨fun c hc => mem_filter.mpr ⟨h.1.1 hc,h.2 hc⟩, h.1.2⟩,
        fun h => ⟨⟨fun c hc => (mem_filter.mp (h.1 hc)).1,h.2⟩, fun c hc => (mem_filter.mp (h.1 hc)).2⟩⟩
    calc
      _ = ∑ i : R, (P.filter fun p => p ⊆ B i).card := sum_congr rfl fun i _ => by rw [restrict, card_powersetCard]
      _ = ∑ p ∈ P, (univ.filter fun i => p ⊆ B i).card := by simp only [card_filter]; rw [sum_comm]
      _ ≤ ∑ _p ∈ P, 1 := sum_le_sum fun p hp => common B h (mem_powersetCard.mp hp).2
      _ = _ := by simp [P]
  have point (i : R) : (S i).card ≤ (if i ∈ X then 1 else 0) + (S i).card.choose 2 := by
    by_cases inX : i ∈ X
    · have numeric : ∀ k : ℕ, k ≤ 1 + k.choose 2 := by
        intro k
        cases k with
        | zero => decide
        | succ k => rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
      simpa only [inX, ↓reduceIte] using numeric (S i).card
    · have empty : S i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro c hc
        obtain ⟨hy,hc'⟩ := mem_filter.mp hc
        exact inX (covered c hy (mem_filter.mpr ⟨mem_univ _,hc'⟩))
      simp [empty]
  have inc : (∑ c ∈ Y, (neighbors B c).card) = ∑ i, (S i).card := (incidence B univ Y).symm
  have one : (∑ i : R, if i ∈ X then 1 else 0) = X.card := by simp
  calc
    _ = _ := inc
    _ ≤ _ := sum_le_sum (s := (univ : Finset R)) (fun i _ => point i)
    _ = X.card + ∑ i, (S i).card.choose 2 := by rw [sum_add_distrib,one]
    _ ≤ _ := Nat.add_le_add_left pairs _

/-- In a hypothetical 71-entry rectangle, at least seven rows have degree
five. They avoid all columns of degree above four. These columns have too
many incidences to fit in the other nine rows. -/
private theorem impossible (B : Blocks) (h : linear B) (big : 71 ≤ ∑ i, (B i).card)
    (mindeg : ∀ c, 4 ≤ (neighbors B c).card) : False := by
  let rowHigh := univ.filter fun i => (B i).card = 5
  let X := univ \ rowHigh
  let Y := univ.filter fun c => 5 ≤ (neighbors B c).card
  have max_row (i : R) : (B i).card ≤ 5 := by
    have low := sum_le_sum (s := B i) (fun c _ => mindeg c)
    have cap : (B i).card * 4 ≤ (B i).card + 15 := by simpa using low.trans (row_star B h i)
    omega
  have seven : 7 ≤ rowHigh.card := by
    have per (i : R) : (B i).card ≤ 4 + (if (B i).card = 5 then 1 else 0) := by
      have := max_row i
      split_ifs <;> omega
    have cap := sum_le_sum (s := (univ : Finset R)) (fun i _ => per i)
    rw [sum_add_distrib, ← card_filter] at cap
    have bound : (∑ i, (B i).card) ≤ 64 + rowHigh.card := by simpa [rowHigh] using cap
    omega
  have nine : X.card ≤ 9 := by
    have he : X.card = 16 - rowHigh.card := by simp [X,card_sdiff_of_subset]
    omega
  have cover (c : C) (hc : c ∈ Y) : neighbors B c ⊆ X := by
    intro i hi
    apply mem_sdiff.mpr
    refine ⟨mem_univ _, ?_⟩
    intro high
    have size : (B i).card = 5 := (mem_filter.mp high).2
    have upper := row_star B h i
    have eq : (∑ _c ∈ B i, 4) = ∑ c ∈ B i, (neighbors B c).card :=
      le_antisymm (sum_le_sum fun c _ => mindeg c) (by simpa [size] using upper)
    have four := (sum_eq_sum_iff_of_le fun c _ => mindeg c).1 eq c (mem_filter.mp hi).2
    have five : 5 ≤ (neighbors B c).card := (mem_filter.mp hc).2
    omega
  have few : Y.card ≤ 2 := by
    by_contra! hmany
    obtain ⟨T,sub,three⟩ := exists_subset_card_eq (show 3 ≤ Y.card by omega)
    have upper := footprint B h X T (fun c hc => cover c (sub hc))
    have low : 15 ≤ ∑ c ∈ T, (neighbors B c).card := by
      calc
        15 = ∑ _c ∈ T, 5 := by simp [three]
        _ ≤ _ := sum_le_sum fun c hc => (mem_filter.mp (sub hc)).2
    have actual : (∑ c ∈ T, (neighbors B c).card) ≤ X.card + 3 := by simpa [three] using upper
    omega
  have outside : (∑ c ∈ univ \ Y, (neighbors B c).card) ≤ (17-Y.card)*4 := by
    calc
      _ ≤ ∑ _c ∈ univ \ Y, 4 := sum_le_sum fun c hc => by
        have hn := (mem_sdiff.mp hc).2
        simp [Y] at hn
        omega
      _ = _ := by simp [card_sdiff_of_subset]
  have small : (∑ c ∈ Y, (neighbors B c).card) ≤ Y.card * 6 := by
    calc
      _ ≤ ∑ _c ∈ Y, 6 := sum_le_sum fun c _ => column_max B h big max_row c
      _ = _ := by simp
  have tight := footprint B h X Y cover
  have total : 71 ≤ (17-Y.card)*4 + ∑ c ∈ Y, (neighbors B c).card := by
    calc
      _ ≤ _ := big
      _ = _ := all_entries B
      _ = _ := (sum_sdiff (f := fun c => (neighbors B c).card) (subset_univ Y)).symm
      _ ≤ _ := Nat.add_le_add_right outside _
  by_cases two : Y.card = 2
  · have inner : (∑ c ∈ Y, (neighbors B c).card) ≤ X.card + 1 := by simpa [two] using tight
    omega
  · omega

/-- Deleting a row leaves at most seventy entries. -/
private theorem delete_row (M : C → C → Bool) (h : ¬ HasAllOnes 2 M) (r₀ : C) : remaining M r₀ ≤ 70 := by
  by_contra! big
  let B : Blocks := fun i => row M (r₀.succAbove i)
  refine impossible B ?_ big ?_
  · intro i j hne
    exact other_row M h (r := r₀.succAbove j) (r₀ := r₀.succAbove i) (P := B i)
      (fun he => hne (Fin.succAbove_right_injective he.symm)) (Subset.rfl : B i ⊆ B i)
  · intro c
    have cap := delete_column ZarankiewiczSixteen.upper M h r₀ c
    change 4 ≤ remainingDegree M r₀ c
    omega

/-- A rectangle-free 17 by 17 matrix has at most 74 ones. -/
public theorem upper : UpperBound 17 2 74 := fun M h =>
  of_row_deletions (by decide : 17*70 < 16*(74+1)) M (delete_row M h)

end LeapsInBounds.Proofs.ZarankiewiczSeventeen
