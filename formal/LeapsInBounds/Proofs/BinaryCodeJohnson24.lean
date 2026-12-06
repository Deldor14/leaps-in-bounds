module

public import LeapsInBounds.Statements.BinaryCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-! Johnson's bound from the leave of a triple packing on 23 coordinates.
The punctured code has distance at least three. Every radius-two shell
contains at least four holes, and a hole belongs to at most eleven shells. -/

namespace LeapsInBounds.Proofs.BinaryCodeJohnson24

open Finset
open scoped symmDiff

private abbrev Mask := Finset (Fin 23)
private def pairs := (univ : Mask).powersetCard 2
private def used (T : Finset Mask) := T.biUnion (fun t => t.powersetCard 2)

private theorem star_size (i : Fin 23) (t : Mask) (hi : i ∈ t) :
    ((t.powersetCard 2).filter (i ∈ ·)).card = t.card - 1 := by
  simpa using card_filter_powersetCard_subset ({i} : Mask) t 2 (by simpa) (by simp)

/-- A packing of triples on 23 points leaves at least four unordered pairs.
The leave has size one modulo three and every point has even leave degree. -/
public theorem leave_four (T : Finset (Finset (Fin 23))) (sizes : ∀ t ∈ T, t.card = 3)
    (pack : (T : Set (Finset (Fin 23))).PairwiseDisjoint (fun t => t.powersetCard 2)) :
    4 ≤ ((univ : Finset (Fin 23)).powersetCard 2 \ T.biUnion (fun t => t.powersetCard 2)).card := by
  change 4 ≤ (pairs \ used T).card
  let U := used T
  have sub : U ⊆ pairs := by
    intro p hp
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp ht).2⟩
  have allpairs : pairs.card = 253 := by simp [pairs, card_powersetCard]; decide
  have counted : U.card = T.card * 3 := by
    rw [show U = T.biUnion (fun t => t.powersetCard 2) from rfl, card_biUnion pack]
    exact sum_const_nat (fun t ht => by rw [card_powersetCard, sizes t ht]; decide)
  have count := card_sdiff_add_card_eq_card sub
  change 4 ≤ (pairs \ U).card
  by_contra! hsmall
  have lone : (pairs \ U).card = 1 := by omega
  obtain ⟨p, hp⟩ := card_eq_one.mp lone
  have hpm : p ∈ pairs \ U := hp ▸ mem_singleton_self _
  have hpair := (mem_powersetCard.mp (mem_sdiff.mp hpm).1).2
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < p.card by omega)
  have evenUsed : Even ((U.filter (i ∈ ·)).card) := by
    change Even (((T.biUnion (fun t => t.powersetCard 2)).filter (i ∈ ·)).card)
    rw [filter_biUnion, card_biUnion]
    · apply Finset.even_sum
      intro t ht
      by_cases hit : i ∈ t
      · rw [star_size _ _ hit, sizes t ht]; decide
      · have hempty : ((t.powersetCard 2).filter (i ∈ ·)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro q hq
          exact hit ((mem_powersetCard.mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2)
        simp [hempty]
    · intro a ha b hb hab
      exact (pack ha hb hab).mono (filter_subset _ _) (filter_subset _ _)
  have full : (pairs.filter (i ∈ ·)).card = 22 := by simpa [pairs] using star_size i univ (mem_univ _)
  have unionEq : {p} ∪ U = pairs := by rw [← hp, sdiff_union_of_subset sub]
  have disjointParts : Disjoint ({p} : Finset Mask) U := by
    rw [← hp]; exact disjoint_sdiff_self_left
  have d := disjointParts.mono (filter_subset (i ∈ ·) _) (filter_subset (i ∈ ·) _)
  rw [← unionEq, filter_union, card_union_of_disjoint d] at full
  have one : (({p} : Finset Mask).filter (i ∈ ·)).card = 1 := by
    rw [filter_true_of_mem (fun q hq => (mem_singleton.mp hq) ▸ hi), card_singleton]
  obtain ⟨k, hk⟩ := evenUsed
  rw [one, hk] at full
  omega

private theorem balance (a b : Mask) :
    (a ∆ b).card + 2 * (a ∩ b).card = a.card + b.card := by
  have h := card_sdiff_add_card_eq_card (show a ∩ b ⊆ a ∪ b from inter_subset_left.trans subset_union_left)
  have eqn := card_union_add_card_inter a b
  rw [symmDiff_eq_sup_sdiff_inf]; change ((a ∪ b) \ (a ∩ b)).card + _ = _
  omega

private theorem triangle (a b c : Mask) : (a ∆ c).card ≤ (a ∆ b).card + (b ∆ c).card := by
  have h := (card_le_card (Finset.symmDiff_subset_union (s := a ∆ b) (t := b ∆ c))).trans (card_union_le _ _)
  simpa only [symmDiff_assoc, symmDiff_symmDiff_cancel_left] using h

private abbrev Separated (C : Finset Mask) := ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 3 ≤ (a ∆ b).card
private def shell (C : Finset Mask) (v : Mask) (k : ℕ) := C.filter (fun c => (v ∆ c).card = k)

private theorem at_most_eleven (C : Finset Mask) (sep : Separated C) (v : Mask) :
    (shell C v 2).card ≤ 11 := by
  let F := shell C v 2
  have disj : (F : Set Mask).PairwiseDisjoint (fun c => v ∆ c) := by
    intro a ha b hb hab
    have bound := sep a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    have h := balance (v ∆ a) (v ∆ b)
    rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff] at h
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    apply disjoint_iff_inter_eq_empty.mpr; apply card_eq_zero.mp
    change ((v ∆ a) ∩ (v ∆ b)).card = 0
    omega
  have total := card_le_univ (F.biUnion (fun c => v ∆ c))
  rw [card_biUnion disj, sum_const_nat (s := F) (f := fun c => (v ∆ c).card) (m := 2) (fun c hc => (mem_filter.mp hc).2)] at total
  change F.card ≤ 11
  simp only [Fintype.card_fin] at total
  omega

private def small (c : Mask) := (insert (∅ : Mask) ((univ : Mask).powersetCard 1)).image (fun p => c ∆ p)

private theorem mem_small {c v : Mask} : v ∈ small c ↔ (c ∆ v).card ≤ 1 := by
  constructor
  · rintro hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    rw [symmDiff_symmDiff_cancel_left]
    rcases mem_insert.mp hp with rfl | hp
    · simp
    · exact ((mem_powersetCard.mp hp).2).le
  · intro h
    apply mem_image.mpr
    refine ⟨c ∆ v, ?_, symmDiff_symmDiff_cancel_left _ _⟩
    by_cases zero : (c ∆ v).card = 0
    · simp [card_eq_zero.mp zero]
    · exact mem_insert_of_mem (mem_powersetCard.mpr ⟨subset_univ _, by omega⟩)

private theorem small_card (c : Mask) : (small c).card = 24 := by
  rw [small, card_image_of_injective _ (symmDiff_right_involutive c).injective, card_insert_of_notMem]
  · simp [card_powersetCard]
  · simp


private def holes (C : Finset Mask) := univ \ C.biUnion small

private theorem four_holes (C : Finset Mask) (sep : Separated C) (c : Mask) (hc : c ∈ C) :
    4 ≤ (shell (holes C) c 2).card := by
  let T := (shell C c 3).image (fun x => c ∆ x)
  have sizes (t : Mask) (ht : t ∈ T) : t.card = 3 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hx).2
  have pack : (T : Set Mask).PairwiseDisjoint (fun t => t.powersetCard 2) := by
    intro t ht u hu htu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    have bound := sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (fun e => htu (congrArg _ e))
    have h := balance (c ∆ x) (c ∆ y)
    rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff] at h
    apply disjoint_left.mpr
    intro p hp hq
    have sub := card_le_card (subset_inter (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hq).1)
    have psz := (mem_powersetCard.mp hp).2
    have sx := (mem_filter.mp hx).2
    have sy := (mem_filter.mp hy).2
    omega
  let L := pairs \ used T
  have translate : L.image (fun p => c ∆ p) ⊆ shell (holes C) c 2 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    have ps := (mem_powersetCard.mp (mem_sdiff.mp hp).1).2
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, by simpa only [symmDiff_symmDiff_cancel_left] using ps⟩
    intro covered
    obtain ⟨y, hy, hit⟩ := mem_biUnion.mp covered
    have near := mem_small.mp hit
    have dist : ((c ∆ y) ∆ p).card ≤ 1 := by simpa only [symmDiff_assoc, symmDiff_left_comm] using near
    have diff : c ≠ y := by
      rintro rfl
      rw [symmDiff_self, bot_symmDiff, ps] at dist
      omega
    have far := sep c hc y hy diff
    have b := balance (c ∆ y) p
    have hle := card_le_card (inter_subset_right (s₁ := c ∆ y) (s₂ := p))
    have ts : (c ∆ y).card = 3 := by omega
    have eqp := eq_of_subset_of_card_le (inter_subset_right (s₁ := c ∆ y) (s₂ := p)) (by omega)
    have pt : p ⊆ c ∆ y := by
      rw [← eqp]
      exact inter_subset_left
    apply (mem_sdiff.mp hp).2
    exact mem_biUnion.mpr ⟨c ∆ y, mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, ts⟩, rfl⟩,
      mem_powersetCard.mpr ⟨pt, ps⟩⟩
  have card := card_le_card translate
  rw [card_image_of_injective _ (symmDiff_right_involutive c).injective] at card
  exact (leave_four T sizes pack).trans card

private theorem mask_bound (C : Finset Mask) (sep : Separated C) : C.card ≤ 344308 := by
  have disj : (C : Set Mask).PairwiseDisjoint small := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro v hva hvb
    have h := triangle a v b
    have h1 := mem_small.mp hva
    have h2 := mem_small.mp hvb
    rw [symmDiff_comm v b] at h
    have := sep a ha b hb hab
    omega
  have space := card_sdiff_add_card_eq_card (subset_univ (C.biUnion small))
  change (holes C).card + (C.biUnion small).card = (univ : Finset Mask).card at space
  rw [card_biUnion disj, sum_const_nat (fun x (_ : x ∈ C) => small_card x)] at space
  simp only [card_univ, Fintype.card_finset, Fintype.card_fin] at space
  have packed := card_mul_le_card_mul (s := C) (t := holes C) (m := 4) (n := 11)
    (r := fun c v : Mask => (c ∆ v).card = 2) (fun c hc => four_holes C sep c hc)
    (fun v _ => by simpa only [bipartiteBelow, shell, symmDiff_comm v] using at_most_eleven C sep v)
  omega

private def bits (x : Fin 24 → Fin 2) : Mask := univ.filter (fun i => x i.succ ≠ 0)

private theorem separated_bits {x y : Fin 24 → Fin 2} (d : 4 ≤ hammingDist x y) :
    3 ≤ (bits x ∆ bits y).card := by
  unfold hammingDist at d
  rw [Fin.card_filter_univ_succ'] at d
  have sub : (univ.filter fun i : Fin 23 => x i.succ ≠ y i.succ) ⊆ bits x ∆ bits y := by
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [mem_symmDiff, bits, mem_filter, mem_univ, true_and, ne_eq, not_not]
    generalize x i.succ = a at h ⊢
    generalize y i.succ = b at h ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  have le := card_le_card sub
  split_ifs at d <;> omega

public theorem upper : BinaryCode.UpperBound 24 4 344308 := by
  intro C hC
  have b := mask_bound (C.image bits) (by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact separated_bits (hC x hx y hy (fun e => hab (congrArg bits e))))
  rw [card_image_of_injOn] at b
  · exact b
  · intro x hx y hy he
    by_contra hn
    have d := separated_bits (hC x hx y hy hn)
    simp [he] at d

end LeapsInBounds.Proofs.BinaryCodeJohnson24
