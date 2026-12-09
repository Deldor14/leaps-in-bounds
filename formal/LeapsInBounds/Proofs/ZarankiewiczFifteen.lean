module

public import LeapsInBounds.Proofs.ZarankiewiczThirteenPoints
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczFifteen

open Finset Zarankiewicz ZarankiewiczPairs
open scoped BigOperators

private abbrev I := Fin 15

private def within (M : I → I → Bool) (U : Finset I) (r : I) := U.filter fun c => c ∈ row M r

private theorem incidence (M : I → I → Bool) (U R : Finset I) :
    (∑ r ∈ R, (within M U r).card) = ∑ c ∈ U, (R.filter fun r => c ∈ row M r).card := by
  simp only [within, card_filter]
  rw [sum_comm]

private theorem column_sum (M : I → I → Bool) (U : Finset I) :
    (∑ r, (within M U r).card) = ∑ c ∈ U, degree M c := incidence M U univ

private theorem all_columns (M : I → I → Bool) : ∑ c, degree M c = ones M := by
  rw [← column_sum M univ, ← sum_rows M]
  simp [within]

/-- Removing two columns leaves a packing of fifteen blocks on thirteen points. -/
private theorem two_columns (M : I → I → Bool) (h : ¬ HasAllOnes 2 M) (htotal : 62 ≤ ones M)
    {c d : I} (hne : d ≠ c) : 7 ≤ degree M c + degree M d := by
  let U := (univ.erase c).erase d
  have hd : d ∈ (univ : Finset I).erase c := mem_erase.mpr ⟨hne, mem_univ _⟩
  have hU : U.card = 13 := by simp [U, card_erase_of_mem, hd]
  have cap := ZarankiewiczThirteenPoints.packing_bound (m := 15) (by decide) (by decide)
    U hU (within M U) (fun _ => filter_subset _ _) (by
      intro p hp
      refine le_trans (card_le_card ?_) (common_rows M h p hp)
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _, fun y hy => (mem_filter.mp ((mem_filter.mp hr).2 hy)).2⟩)
  rw [column_sum] at cap
  have all := (sum_erase_add univ (degree M) (mem_univ c)).trans (all_columns M)
  have both := sum_erase_add (univ.erase c) (degree M) hd
  change (∑ j ∈ U, degree M j) + degree M d = _ at both
  have total : 62 ≤ 55 + degree M d + degree M c := calc
    62 ≤ ones M := htotal
    _ = ((∑ j ∈ U, degree M j) + degree M d) + degree M c :=
      all.symm.trans (congrArg (· + degree M c) both.symm)
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right cap _) _
  omega

private theorem heavy_row_bound (M : I → I → Bool) (h : ¬ HasAllOnes 2 M) (U : Finset I)
    (mindeg : ∀ c ∈ U, 4 ≤ degree M c) (r : I) : (within M U r).card ≤ 4 := by
  by_contra! hmany
  obtain ⟨P, hP, hcard⟩ := exists_subset_card_eq (show 5 ≤ (within M U r).card by omega)
  have lower : 20 ≤ ∑ c ∈ P, degree M c := by
    calc
      20 = ∑ _c ∈ P, 4 := by simp [hcard]
      _ ≤ _ := sum_le_sum fun c hc => mindeg c (mem_filter.mp (hP hc)).1
  have cap := neighborhood_capacity M h (show P ⊆ row M r from fun c hc => (mem_filter.mp (hP hc)).2)
  rw [hcard] at cap
  omega

/-- No 15 by 15 rectangle-free matrix has 62 ones. -/
public theorem upper : UpperBound 15 2 61 := by
  intro M h
  by_contra! htotal
  have light : ∃ c, degree M c ≤ 3 := by
    by_contra! mindeg
    have rows : ∀ r, (row M r).card ≤ 4 := by
      intro r
      simpa [within] using heavy_row_bound M h univ (fun c _ => mindeg c) r
    have cap : ∑ r, (row M r).card ≤ ∑ _ : I, 4 := sum_le_sum fun r _ => rows r
    rw [sum_rows] at cap
    have : (∑ _ : I, 4) = 60 := by decide
    omega
  obtain ⟨c, hc⟩ := light
  let U : Finset I := univ.erase c
  have hU : U.card = 14 := by simp [U, card_erase_of_mem]
  have remaining : 59 ≤ ∑ j ∈ U, degree M j := by
    have eq := (sum_erase_add univ (degree M) (mem_univ c)).trans (all_columns M)
    change (∑ j ∈ U, degree M j) + degree M c = _ at eq
    omega
  have rows : ∀ r, (within M U r).card ≤ 4 := heavy_row_bound M h U (by
    intro j hj
    have := two_columns M h htotal (mem_erase.mp hj).1
    omega)
  have heavy : ∃ j ∈ U, 5 ≤ degree M j := by
    by_contra! low
    have cap : ∑ j ∈ U, degree M j ≤ ∑ _j ∈ U, 4 := sum_le_sum fun j hj => by have := low j hj; omega
    simpa [hU] using (show 59 ≤ ∑ _j ∈ U, 4 from remaining.trans cap)
  obtain ⟨j, hj, hjdeg⟩ := heavy
  obtain ⟨R, hR, hcard⟩ := exists_subset_card_eq hjdeg
  have hpart := sum_sdiff (f := fun r => (within M U r).card) (subset_univ R)
  have hrest : ∑ r ∈ univ \ R, (within M U r).card ≤ 40 := by
    calc
      _ ≤ ∑ _r ∈ univ \ R, 4 := sum_le_sum fun r _ => rows r
      _ = 40 := by simp [card_sdiff_of_subset (subset_univ R), hcard]
  have lower : 19 ≤ ∑ r ∈ R, (within M U r).card := by
    have total : 59 ≤ 40 + ∑ r ∈ R, (within M U r).card := calc
      59 ≤ ∑ r, (within M U r).card := (column_sum M U).symm ▸ remaining
      _ = _ := hpart.symm
      _ ≤ _ := Nat.add_le_add_right hrest _
    omega
  have upper : (∑ r ∈ R, (within M U r).card) ≤ 18 := by
    rw [incidence]
    calc
      _ ≤ ∑ k ∈ U, ((if k = j then 4 else 0) + 1) := by
        refine sum_le_sum fun k hk => ?_
        by_cases he : k = j
        · simpa [he, hcard] using card_le_card (filter_subset (fun r => k ∈ row M r) R)
        · simp only [he, ↓reduceIte, Nat.zero_add]
          refine le_trans (card_le_card ?_) (common_rows M h {k,j} (by simp [he]))
          intro r hr
          obtain ⟨hrR, hkrow⟩ := mem_filter.mp hr
          exact mem_filter.mpr ⟨mem_univ _, insert_subset hkrow (singleton_subset_iff.mpr (mem_filter.mp (hR hrR)).2)⟩
      _ = 18 := by simp [sum_add_distrib, hj, hU]
  omega

end LeapsInBounds.Proofs.ZarankiewiczFifteen
