module

public import LeapsInBounds.Statements.BinaryCode
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A parity refinement of sphere packing in the binary cube.
After puncturing a distance-four code of odd length `n ≥ 3`, every noncenter
is within distance one of an uncovered word. Counting this cover gives the
upper bound `2^(n-1) / (n+1)` with natural division. -/

namespace LeapsInBounds.Proofs.BinaryCodeEvenPacking

open Finset
open scoped symmDiff

variable {ι : Type*} [DecidableEq ι]

/-- A translate in the binary cube, with words represented by their supports. -/
@[expose] public def translate (R : Finset (Finset ι)) (c : Finset ι) :=
  R.image fun t => c ∆ t

private theorem mem_translate {R : Finset (Finset ι)} {c z : Finset ι} :
    z ∈ translate R c ↔ c ∆ z ∈ R := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    simpa only [symmDiff_symmDiff_cancel_left] using ht
  · intro h
    exact mem_image.mpr ⟨c ∆ z, h, symmDiff_symmDiff_cancel_left _ _⟩

private theorem translate_card (R : Finset (Finset ι)) (c : Finset ι) :
    (translate R c).card = R.card :=
  card_image_of_injective _ (symmDiff_right_involutive c).injective

/-- Two distinct translates meet in pairs, exchanged by translation by the
symmetric difference of their centers. -/
public theorem even_inter_translate (R : Finset (Finset ι)) {v c : Finset ι} (h : v ≠ c) :
    Even (translate R v ∩ translate R c).card := by
  let g (z : Finset ι) := v ∆ (c ∆ z)
  have vg (z) : v ∆ g z = c ∆ z := symmDiff_symmDiff_cancel_left _ _
  have cg (z) : c ∆ g z = v ∆ z := by
    dsimp [g]
    rw [symmDiff_left_comm c v, symmDiff_symmDiff_cancel_left]
  apply ZMod.natCast_eq_zero_iff_even.mp
  suffices hs : ∑ _z ∈ translate R v ∩ translate R c, (1 : ZMod 2) = 0 by simpa using hs
  apply sum_involution (fun z _ => g z)
  · intros; decide
  · intro z _ _ he
    have e : c ∆ z = v ∆ z := (vg z).symm.trans (congrArg (v ∆ ·) he)
    exact h ((symmDiff_left_involutive z).injective e).symm
  · intro z hz
    obtain ⟨hv, hc⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨mem_translate.mpr ((vg z).symm ▸ mem_translate.mp hc),
      mem_translate.mpr ((cg z).symm ▸ mem_translate.mp hv)⟩
  · intro z _
    apply (symmDiff_right_involutive v).injective
    exact (vg (g z)).trans (cg z)

/-- For a packing by translates of an odd-sized set, translating the same
set about the holes covers every noncenter. Here `holes` is their count. -/
public theorem odd_packing_count [Fintype ι] (R C : Finset (Finset ι)) (odd : Odd R.card)
    (disj : (C : Set (Finset ι)).PairwiseDisjoint (translate R)) :
    ∃ holes : ℕ, holes + C.card * R.card = 2 ^ Fintype.card ι ∧
      2 ^ Fintype.card ι ≤ C.card + holes * R.card := by
  let B := C.biUnion (translate R)
  let H := (univ : Finset (Finset ι)) \ B
  have covers : (univ \ C) ⊆ H.biUnion (translate R) := by
    intro v hv
    by_contra hn
    have sub : translate R v ⊆ B := by
      intro z hz
      by_contra hb
      apply hn
      exact mem_biUnion.mpr ⟨z, mem_sdiff.mpr ⟨mem_univ _, hb⟩,
        mem_translate.mpr ((symmDiff_comm v z) ▸ mem_translate.mp hz)⟩
    have ev : Even (translate R v ∩ B).card := by
      change Even (translate R v ∩ C.biUnion (translate R)).card
      rw [inter_biUnion, card_biUnion]
      · apply Finset.even_sum
        intro c hc
        exact even_inter_translate R (fun he => (mem_sdiff.mp hv).2 (he ▸ hc))
      · intro a ha b hb hab
        exact (disj ha hb hab).mono inter_subset_right inter_subset_right
    rw [inter_eq_left.mpr sub, translate_card] at ev
    obtain ⟨k, hk⟩ := odd
    obtain ⟨j, hj⟩ := ev
    omega
  have sizeB : B.card = C.card * R.card := by
    change (C.biUnion (translate R)).card = _
    rw [card_biUnion disj]
    exact sum_const_nat (fun x _ => translate_card R x)
  have total := card_sdiff_add_card_eq_card (subset_univ B)
  have complement := card_sdiff_add_card_eq_card (subset_univ C)
  have coverSize := (card_le_card covers).trans (card_biUnion_le ..)
  rw [sum_const_nat (fun x (_ : x ∈ H) => translate_card R x)] at coverSize
  simp only [card_univ, Fintype.card_finset] at total complement
  exact ⟨H.card, sizeB ▸ total, by omega⟩

private abbrev Mask (k : ℕ) := Finset (Fin k)
private def ball (k : ℕ) := insert (∅ : Mask k) ((univ : Mask k).powersetCard 1)
private theorem ball_card (k : ℕ) : (ball k).card = k + 1 := by
  simp [ball, card_insert_of_notMem, card_powersetCard]

private theorem ball_small {k : ℕ} {x : Mask k} (h : x ∈ ball k) : x.card ≤ 1 := by
  rcases mem_insert.mp h with rfl | hx
  · simp
  · exact (mem_powersetCard.mp hx).2.le

private abbrev Separated {k : ℕ} (C : Finset (Mask k)) :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 3 ≤ (a ∆ b).card

private theorem mask_bound {k : ℕ} (hk : 0 < k) (odd : Odd (k + 1))
    (C : Finset (Mask k)) (sep : Separated C) : C.card ≤ 2 ^ k / (k + 2) := by
  have disj : (C : Set (Mask k)).PairwiseDisjoint (translate (ball k)) := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro z hz hz'
    have h := (card_le_card (Finset.symmDiff_subset_union (s := a ∆ z) (t := z ∆ b))).trans
      (card_union_le _ _)
    rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left, symmDiff_comm z b] at h
    have := ball_small (mem_translate.mp hz)
    have := ball_small (mem_translate.mp hz')
    have := sep a ha b hb hab
    omega
  obtain ⟨holes, volume, cover⟩ := odd_packing_count (ball k) C (by rwa [ball_card]) disj
  rw [ball_card, Fintype.card_fin] at volume cover
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  by_contra! h
  have scaled := congrArg (· * (k + 1)) volume
  have strict := Nat.mul_lt_mul_of_pos_left h hk
  nlinarith only [scaled, cover, strict]

private def bits {k : ℕ} (x : Fin (k + 1) → Fin 2) : Mask k := univ.filter (fun i => x i.succ ≠ 0)

private theorem separated_bits {k : ℕ} {x y : Fin (k + 1) → Fin 2} (d : 4 ≤ hammingDist x y) :
    3 ≤ (bits x ∆ bits y).card := by
  unfold hammingDist at d
  rw [Fin.card_filter_univ_succ'] at d
  have sub : (univ.filter fun i : Fin k => x i.succ ≠ y i.succ) ⊆ bits x ∆ bits y := by
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [mem_symmDiff, bits, mem_filter, mem_univ, true_and, ne_eq, not_not]
    generalize x i.succ = a at h ⊢
    generalize y i.succ = b at h ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  have le := card_le_card sub
  split_ifs at d <;> omega

/-- Parity-refined sphere packing for binary distance-four codes of odd
length at least three. Natural division takes the floor. -/
public theorem odd_length_upper {n : ℕ} (hn : 3 ≤ n) (odd : Odd n) :
    BinaryCode.UpperBound n 4 (2 ^ (n - 1) / (n + 1)) := by
  obtain _ | k := n
  · omega
  intro C hC
  have b := mask_bound (k := k) (by omega) odd (C.image bits) (by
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

public theorem upper : BinaryCode.UpperBound 15 4 1024 :=
  odd_length_upper (by decide) (by decide)

public theorem upper_19 : BinaryCode.UpperBound 19 4 13107 :=
  odd_length_upper (by decide) (by decide)

public theorem upper_23 : BinaryCode.UpperBound 23 4 174762 :=
  odd_length_upper (by decide) (by decide)

public theorem upper_27 : BinaryCode.UpperBound 27 4 2396745 :=
  odd_length_upper (by decide) (by decide)

end LeapsInBounds.Proofs.BinaryCodeEvenPacking
