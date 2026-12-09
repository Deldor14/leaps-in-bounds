module

public import LeapsInBounds.Proofs.ZarankiewiczFifteen
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczSixteen

open Finset Zarankiewicz ZarankiewiczPairs
open scoped BigOperators

private abbrev I := Fin 16
private abbrev Mat := I → I → Bool

private def flip (M : Mat) (r c : I) := M c r

private theorem flip_free (M : Mat) (h : ¬ HasAllOnes 2 M) : ¬HasAllOnes 2 (flip M) := by
  rintro ⟨R,C,hR,hC,ha⟩
  exact h ⟨C,R,hC,hR,fun r hr c hc => ha c hc r hr⟩

private theorem flip_mem (M : Mat) (r c : I) : r ∈ row (flip M) c ↔ c ∈ row M r :=
  ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
   fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩

private theorem degree_flip (M : Mat) (c : I) : degree M c = (row (flip M) c).card := by
  apply congrArg Finset.card
  ext r
  exact ⟨fun hr => (flip_mem M r c).2 (mem_filter.mp hr).2,
    fun hr => mem_filter.mpr ⟨mem_univ _, (flip_mem M r c).1 hr⟩⟩

private theorem flip_ones (M : Mat) : ones (flip M) = ones M := by
  calc
    _ = ∑ c, degree M c := (sum_rows (flip M)).symm.trans
      (sum_congr rfl fun c _ => (degree_flip M c).symm)
    _ = ∑ r, (row M r).card := by
      simp only [degree, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← card_filter]
      simp
    _ = _ := sum_rows M

private def remainingDegree (M : Mat) (r₀ c : I) :=
  (univ.filter fun i : Fin 15 => c ∈ row M (r₀.succAbove i)).card

private def remaining (M : Mat) (r₀ : I) := ∑ i : Fin 15, (row M (r₀.succAbove i)).card

private theorem remaining_columns (M : Mat) (r₀ : I) :
    remaining M r₀ = ∑ c, remainingDegree M r₀ c := by
  simp only [remaining, remainingDegree, row, mem_filter, mem_univ, true_and, card_filter]
  rw [sum_comm]

private theorem delete_column (M : Mat) (h : ¬ HasAllOnes 2 M) (r₀ j : I) :
    remaining M r₀ ≤ remainingDegree M r₀ j + 61 := by
  let T (i k : Fin 15) := M (r₀.succAbove i) (j.succAbove k)
  have ht : ¬ HasAllOnes 2 T := by
    rintro ⟨R,C,hR,hC,ha⟩
    refine h ⟨R.image r₀.succAbove, C.image j.succAbove, ?_, ?_, ?_⟩
    · simpa only [card_image_of_injective _ (@Fin.succAbove_right_injective _ r₀)] using hR
    · simpa only [card_image_of_injective _ (@Fin.succAbove_right_injective _ j)] using hC
    · intro r hr c hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
      exact ha i hi k hk
  have cap := ZarankiewiczFifteen.upper T ht
  have sub : ∑ k : Fin 15, remainingDegree M r₀ (j.succAbove k) = ones T := by
    rw [← sum_rows T]
    simp only [remainingDegree, row, card_filter, mem_filter, mem_univ, true_and, T]
    rw [sum_comm]
  rw [remaining_columns, Fin.sum_univ_succAbove _ j, sub]
  omega

/-- Deleting a row leaves at most 64 entries: otherwise every residual column
has degree four or more, and five columns of a heavy row would need twenty entries. -/
private theorem delete_row (M : Mat) (h : ¬ HasAllOnes 2 M) (r₀ : I) :
    remaining M r₀ ≤ 64 := by
  by_contra! hmany
  have columns (c : I) : 4 ≤ remainingDegree M r₀ c := by have := delete_column M h r₀ c; omega
  have heavy : ∃ i : Fin 15, 5 ≤ (row M (r₀.succAbove i)).card := by
    by_contra! hsmall
    have cap : remaining M r₀ ≤ ∑ _ : Fin 15, 4 :=
      sum_le_sum fun i _ => by have := hsmall i; omega
    have : (∑ _ : Fin 15, 4) = 60 := by decide
    omega
  obtain ⟨i, hi⟩ := heavy
  obtain ⟨P, hP, hcard⟩ := exists_subset_card_eq hi
  have low : 20 ≤ ∑ c ∈ P, remainingDegree M r₀ c := by
    calc
      20 = ∑ _c ∈ P, 4 := by simp [hcard]
      _ ≤ _ := sum_le_sum fun c _ => columns c
  have high : (∑ c ∈ P, remainingDegree M r₀ c) ≤ 19 := by
    calc
      _ = ∑ k : Fin 15, (P.filter fun c => c ∈ row M (r₀.succAbove k)).card := by
        simp only [remainingDegree, card_filter]
        rw [sum_comm]
      _ ≤ ∑ k : Fin 15, ((if k = i then 4 else 0) + 1) := by
        refine sum_le_sum fun k _ => ?_
        by_cases he : k = i
        · simpa [he,hcard] using card_le_card (filter_subset (fun c => c ∈ row M (r₀.succAbove k)) P)
        · simpa [he] using other_row M h (fun hk => he (Fin.succAbove_right_injective hk)) hP
      _ = 19 := by simp [sum_add_distrib]
  omega

private theorem row_min (M : Mat) (h : ¬ HasAllOnes 2 M) (ht : 68 ≤ ones M) (r : I) :
    4 ≤ (row M r).card := by
  have total : ones M = (row M r).card + remaining M r :=
    (sum_rows M).symm.trans (Fin.sum_univ_succAbove _ r)
  have := delete_row M h r
  omega

private theorem min_col (M : Mat) (h : ¬ HasAllOnes 2 M) (ht : 68 ≤ ones M) (c : I) :
    4 ≤ degree M c := by
  rw [degree_flip]
  exact row_min (flip M) (flip_free M h) (by rwa [flip_ones]) c

private theorem row_max (M : Mat) (h : ¬ HasAllOnes 2 M) (ht : 68 ≤ ones M) (r : I) :
    (row M r).card ≤ 5 := by
  have low := sum_le_sum (s := row M r) (fun c _ => min_col M h ht c)
  have high := neighborhood_capacity M h (Subset.rfl : row M r ⊆ row M r)
  have bound : (row M r).card * 4 ≤ (row M r).card + 15 := by simpa using low.trans high
  omega

private def heavy (M : Mat) := univ.filter fun r => (row M r).card = 5

private theorem four_heavy (M : Mat) (h : ¬HasAllOnes 2 M) (ht : 68 ≤ ones M) :
    4 ≤ (heavy M).card := by
  have point (r : I) : (row M r).card ≤ 4 + (if (row M r).card = 5 then 1 else 0) := by
    have := row_max M h ht r
    split_ifs <;> omega
  have bound := sum_le_sum (s := (univ : Finset I)) (fun r _ => point r)
  rw [sum_rows, sum_add_distrib, ← card_filter] at bound
  have total : ones M ≤ 64 + (heavy M).card := by simpa [heavy] using bound
  omega

private theorem heavy_avoids_heavy (M : Mat) (h : ¬ HasAllOnes 2 M) (ht : 68 ≤ ones M)
    {r : I} (hr : r ∈ heavy M) {c : I} (hc : c ∈ row M r) : c ∉ heavy (flip M) := by
  have size : (row M r).card = 5 := (mem_filter.mp hr).2
  have high := neighborhood_capacity M h (Subset.rfl : row M r ⊆ row M r)
  have eq : (∑ _c ∈ row M r, 4) = ∑ c ∈ row M r, degree M c :=
    le_antisymm (sum_le_sum fun c _ => min_col M h ht c) (by simpa [size] using high)
  have d := (sum_eq_sum_iff_of_le fun c _ => min_col M h ht c).1 eq c hc
  intro included
  have hc' : degree M c = 5 := (degree_flip M c).trans (mem_filter.mp included).2
  omega

/-- Four five-entry rows have at least fourteen distinct neighbors: their
twenty incidences can repeat at most once for each of the six row pairs. -/
public theorem upper : UpperBound 16 2 67 := by
  intro M h
  by_contra! htotal
  obtain ⟨R, hR, hcard⟩ := exists_subset_card_eq (four_heavy M h htotal)
  let H := heavy (flip M)
  have hc : 4 ≤ H.card := four_heavy (flip M) (flip_free M h) (by rwa [flip_ones])
  let B (c : I) := R ∩ row (flip M) c
  have incidence : ∑ c, (B c).card = 20 := by
    calc
      _ = ∑ r ∈ R, (row M r).card := by
        have hB (c : I) : B c = R.filter fun r => c ∈ row M r := by
          ext r
          simp only [B, mem_inter, mem_filter, flip_mem]
        simp only [hB, card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [← card_filter]
        simp
      _ = ∑ _r ∈ R, 5 := sum_congr rfl fun r hr => (mem_filter.mp (hR hr)).2
      _ = 20 := by simp [hcard]
  have budget : (∑ c, (B c).card.choose 2) ≤ 6 := by
    let P := R.powersetCard 2
    have restrict (c : I) : (P.filter fun p => p ⊆ row (flip M) c) = (B c).powersetCard 2 := by
      ext p
      simp only [P, B, mem_filter, mem_powersetCard, subset_inter_iff]
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    have cap := count_pairs (flip M) (flip_free M h) P fun p hp => (mem_powersetCard.mp hp).2
    calc
      _ = ∑ c : I, (P.filter fun p => p ⊆ row (flip M) c).card := by
        refine sum_congr rfl fun c _ => ?_
        rw [restrict, card_powersetCard]
      _ ≤ P.card := cap
      _ = 6 := by simp [P, hcard]; decide
  have point (c : I) : (B c).card ≤ (if c ∈ H then 0 else 1) + (B c).card.choose 2 := by
    by_cases inH : c ∈ H
    · have empty : B c = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro r hr
        have hr' := mem_inter.mp hr
        have hadj : c ∈ row M r := (flip_mem M r c).1 hr'.2
        exact heavy_avoids_heavy M h htotal (hR hr'.1) hadj inH
      simp [empty]
    · have card_le : (B c).card ≤ 4 := (card_le_card inter_subset_left).trans_eq hcard
      have table : ∀ t : Fin 5, t.val ≤ 1 + t.val.choose 2 := by decide
      simpa only [inH, ↓reduceIte] using table ⟨(B c).card, Nat.lt_succ_of_le card_le⟩
  have bound := sum_le_sum (s := (univ : Finset I)) (fun c _ => point c)
  have unused : (∑ c : I, if c ∈ H then 0 else 1) = 16 - H.card := by
    calc
      _ = ∑ c : I, if c ∈ univ \ H then 1 else 0 := by
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : c ∈ H <;> simp [hc]
      _ = (univ.filter fun c : I => c ∈ univ \ H).card := (card_filter _ _).symm
      _ = (univ \ H).card := by congr 1; ext c; simp
      _ = _ := by simp [card_sdiff_of_subset]
  rw [incidence, sum_add_distrib, unused] at bound
  omega

end LeapsInBounds.Proofs.ZarankiewiczSixteen
