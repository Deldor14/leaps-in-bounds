module

public import LeapsInBounds.Statements.Superpermutation
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# The rotation lower bound for superpermutations

Ashlock and Tillotson's bound is n! + (n−1)! + n − 2. A run of adjacent
permutation windows continues cyclically: the symbol coming in must be
the symbol that just left. Thus n+1 consecutive starting positions cannot
all represent different permutations. Count one representative per
permutation by splitting the possible starts into blocks of size n+1.
-/

namespace LeapsInBounds.Proofs.SuperpermutationRotations

open Finset

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

private def Reads {n : ℕ} (word : ℕ → Fin n) (i : ℕ) (p : Perm n) : Prop :=
  ∀ j : Fin n, word (i + j.val) = p j

/-- Two consecutive permutation windows have the same outgoing and incoming symbol. -/
private lemma wrap {n : ℕ} (word : ℕ → Fin (n + 1)) (i : ℕ) {p q : Perm (n + 1)}
    (hp : Reads word i p) (hq : Reads word (i + 1) q) :
    word i = word (i + (n + 1)) := by
  obtain ⟨j, hj⟩ := q.surjective (p 0)
  have last : j.val = n := by
    by_contra h
    have hlt : j.val + 1 < n + 1 := by omega
    let k : Fin (n + 1) := ⟨j.val + 1, hlt⟩
    have eq : p k = p 0 := by
      rw [← hp k, ← hj, ← hq j]
      congr 1
      dsimp [k]; omega
    have hk := congrArg Fin.val (p.injective eq)
    simp [k] at hk
  have a := hp 0
  have b := hq j
  simp only [Fin.val_zero, add_zero] at a
  rw [last, show i + 1 + n = i + (n + 1) by omega, hj] at b
  exact a.trans b.symm

private lemma split_count (S : Finset ℕ) (b c : ℕ) :
    (S ∩ range (b + c)).card ≤ (S ∩ range b).card + (S ∩ Ico b (b + c)).card := by
  have sub : S ∩ range (b + c) ⊆ (S ∩ range b) ∪ (S ∩ Ico b (b + c)) := by
    intro i hi
    simp only [mem_inter, mem_range] at hi
    by_cases h : i < b
    · exact mem_union_left _ (mem_inter.mpr ⟨hi.1, mem_range.mpr h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hi.1, mem_Ico.mpr ⟨by omega, hi.2⟩⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

private lemma blocks (S : Finset ℕ) (n : ℕ)
    (miss : ∀ i, ¬ Ico i (i + n + 1) ⊆ S) (q : ℕ) :
    (S ∩ range (q * (n + 1))).card ≤ q * n := by
  induction q with
  | zero => simp
  | succ q ih =>
    let b := q * (n + 1)
    have strict : S ∩ Ico b (b + n + 1) ⊂ Ico b (b + n + 1) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, ?_⟩
      intro eq
      exact miss b (eq ▸ (inter_subset_left : S ∩ Ico b (b + n + 1) ⊆ S))
    have cap := card_lt_card strict
    simp only [Nat.card_Ico] at cap
    have split := split_count S b (n + 1)
    rw [← Nat.add_assoc] at split
    change (S ∩ range b).card ≤ q * n at ih
    rw [Nat.succ_mul, Nat.succ_mul]
    change (S ∩ range (b + (n + 1))).card ≤ q * n + n
    rw [← Nat.add_assoc]
    omega

/-- The Ashlock–Tillotson lower bound, for every positive alphabet size. -/
public theorem lower (n : ℕ) (hn : 1 ≤ n) :
    Superpermutation.LowerBound n (n.factorial + (n - 1).factorial + n - 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  intro s hs
  classical
  let word (i : ℕ) := s[i]?.getD (0 : Fin (r + 1))
  have occurrence (p : Perm (r + 1)) : ∃ i, i + (r + 1) ≤ s.length ∧ Reads word i p := by
    obtain ⟨a, b, hab⟩ := hs p
    refine ⟨a.length, ?_, ?_⟩
    · rw [← hab]; simp
    · intro j
      dsimp [word]
      rw [← hab, List.append_assoc, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simpa using j.isLt)]
      simp only [List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
  choose start bound reads using occurrence
  have inj : Function.Injective start := by
    intro p q eq
    ext j
    rw [← reads p j, eq, reads q j]
  let S := univ.image start
  have count : S.card = (r + 1).factorial := by
    simp [S, card_image_of_injective _ inj, Fintype.card_perm]
  have miss (i : ℕ) : ¬ Ico i (i + (r + 1) + 1) ⊆ S := by
    intro all
    have rep (k : ℕ) (hk : k ≤ r + 1) : ∃ p, start p = i + k := by
      have mem := all (mem_Ico.mpr (show i ≤ i + k ∧ i + k < i + (r + 1) + 1 by omega))
      simpa [S] using mem
    obtain ⟨p, hp⟩ := rep 0 (by omega)
    simp only [add_zero] at hp
    obtain ⟨q, hq⟩ := rep (r + 1) le_rfl
    have eq : p = q := by
      apply Equiv.ext
      intro j
      rw [← reads p j, ← reads q j, hp, hq]
      obtain ⟨u, hu⟩ := rep j.val (by omega)
      obtain ⟨v, hv⟩ := rep (j.val + 1) (by omega)
      have ru := reads u
      have rv := reads v
      rw [hu] at ru
      rw [hv, ← Nat.add_assoc] at rv
      simpa only [Nat.add_right_comm i j.val (r + 1)] using wrap word (i + j.val) ru rv
    have := congrArg start eq
    omega
  let q := r.factorial - 1
  have hq : r.factorial = q + 1 := by dsimp [q]; have := r.factorial_pos; omega
  have prod : (r + 1) * r.factorial + q = q * (r + 2) + (r + 1) := by rw [hq]; ring
  have prod' : (r + 1) * r.factorial = q * (r + 1) + (r + 1) := by rw [hq]; ring
  by_contra! h
  simp only [Nat.add_sub_cancel, Nat.factorial_succ] at h count
  let b := q * (r + 2)
  have small : S ⊆ range (b + r) := by
    intro k hk
    obtain ⟨p, -, rfl⟩ := mem_image.mp hk
    have := bound p
    apply mem_range.mpr
    dsimp [b]
    omega
  have full : S ∩ range (b + r) = S := inter_eq_left.mpr small
  have split := split_count S b r
  rw [full, count] at split
  have cap := blocks S (r + 1) miss q
  have tail := card_le_card (inter_subset_right (s₁ := S) (s₂ := Ico b (b + r)))
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at tail
  change (S ∩ range b).card ≤ q * (r + 1) at cap
  omega

public theorem lower_4 : Superpermutation.LowerBound 4 32 := lower 4 (by decide)
public theorem lower_5 : Superpermutation.LowerBound 5 147 := lower 5 (by decide)
public theorem lower_6 : Superpermutation.LowerBound 6 844 := lower 6 (by decide)
public theorem lower_7 : Superpermutation.LowerBound 7 5765 := lower 7 (by decide)
public theorem lower_8 : Superpermutation.LowerBound 8 45366 := lower 8 (by decide)
public theorem lower_9 : Superpermutation.LowerBound 9 403207 := lower 9 (by decide)

end LeapsInBounds.Proofs.SuperpermutationRotations
