module

public import LeapsInBounds.Statements.BinaryCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Single-error sphere packing after puncturing a binary code

Deleting one coordinate from distinct words of a distance-four code leaves
them at distance at least three. Their radius-one balls are disjoint, and
each contains the unchanged word and one word for every possible bit flip.
-/

public section

namespace LeapsInBounds.Proofs.BinaryCodePuncturedPacking

open Finset

private def flip (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

private theorem flip_ne (b : Fin 2) : flip b ≠ b := by
  fin_cases b <;> decide

/-- Apply the specified single-bit error, or keep the original word. -/
private def received {n : ℕ} (x : Fin n → Fin 2) : Option (Fin n) → Fin n → Fin 2
  | none => x
  | some i => Function.update x i (flip (x i))

private theorem received_injective {n : ℕ} (x : Fin n → Fin 2) :
    Function.Injective (received x) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have he := congrFun h j
      simp only [received, Function.update_self] at he
      exact False.elim (flip_ne _ he.symm)
  | some i =>
    cases b with
    | none =>
      have he := congrFun h i
      simp only [received, Function.update_self] at he
      exact False.elim (flip_ne _ he)
    | some j =>
      by_contra hn
      have hij : i ≠ j := fun e => hn (congrArg some e)
      have he := congrFun h i
      simp only [received, Function.update_self, Function.update_of_ne hij] at he
      exact flip_ne _ he

private theorem dist_received_le_one {n : ℕ} (x : Fin n → Fin 2) (e : Option (Fin n)) :
    hammingDist x (received x e) ≤ 1 := by
  cases e with
  | none => simp [received]
  | some i =>
    calc hammingDist x (received x (some i)) ≤ ({i} : Finset (Fin n)).card := by
           apply card_le_card
           intro j hj
           by_contra hn
           have hji : j ≠ i := by simpa using hn
           exact (mem_filter.mp hj).2 (by simp [received, Function.update_of_ne hji])
         _ = 1 := card_singleton _

private theorem dist_le_tail_add_one {n : ℕ} (x y : Fin (n+1) → Fin 2) :
    hammingDist x y ≤ hammingDist (Fin.tail x) (Fin.tail y) + 1 := by
  have h : hammingDist x y =
      (if x 0 = y 0 then 0 else 1) + hammingDist (Fin.tail x) (Fin.tail y) := by
    conv_lhs => rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y]
    unfold hammingDist
    rw [Fin.card_filter_univ_succ']
    simp only [Fin.cons_zero, Fin.cons_succ, ne_eq]
    split_ifs <;> simp
  rw [h]
  split_ifs <;> omega

/-- At distance at least four, deleting one of the coordinates gives disjoint
radius-one balls among the remaining binary words. -/
theorem punctured_packing {n : ℕ} (C : Finset (Fin (n+1) → Fin 2))
    (hC : BinaryCode.IsCode 4 C) : C.card * (n+1) ≤ 2^n := by
  let f : C × Option (Fin n) → Fin n → Fin 2 := fun p => received (Fin.tail p.1.val) p.2
  have hf : Function.Injective f := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    change received (Fin.tail x.val) i = received (Fin.tail y.val) j at he
    have hxy : x = y := by
      by_contra hn
      have hmin := hC x.val x.property y.val y.property (fun e => hn (Subtype.ext e))
      have hleft := dist_received_le_one (Fin.tail x.val) i
      have hright := dist_received_le_one (Fin.tail y.val) j
      rw [← he, hammingDist_comm] at hright
      have htri := hammingDist_triangle (Fin.tail x.val) (received (Fin.tail x.val) i) (Fin.tail y.val)
      have hpunct := dist_le_tail_add_one x.val y.val
      omega
    subst y
    exact Prod.ext rfl (received_injective (Fin.tail x.val) he)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf

/-- Sixteen is an upper bound for length-eight binary codes of minimum distance four. -/
theorem upper_8_4 : BinaryCode.UpperBound 8 4 16 := by
  intro C hC
  have h := punctured_packing (n := 7) C hC
  omega

end LeapsInBounds.Proofs.BinaryCodePuncturedPacking
