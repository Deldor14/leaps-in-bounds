module

public import LeapsInBounds.Statements.BinaryCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! The punctured binary sphere-packing argument with subsets of coordinates as
error patterns. At length 23 the ball of radius three has 2048 words. -/

namespace LeapsInBounds.Proofs.BinaryCodeGolayPacking

open Finset

private def errors (n r : ℕ) : Finset (Finset (Fin n)) :=
  (range (r + 1)).biUnion fun k => (univ : Finset (Fin n)).powersetCard k

private theorem errors_card (n r : ℕ) :
    (errors n r).card = ∑ k ∈ range (r + 1), n.choose k := by
  unfold errors
  rw [card_biUnion]
  · simp [card_powersetCard]
  · intro j _ k _ hjk
    apply disjoint_left.mpr
    intro s hj hk
    exact hjk ((mem_powersetCard.mp hj).2.symm.trans (mem_powersetCard.mp hk).2)

private theorem error_size {n r : ℕ} {s : Finset (Fin n)} (hs : s ∈ errors n r) :
    s.card ≤ r := by
  obtain ⟨k, hk, hs⟩ := mem_biUnion.mp hs
  rw [(mem_powersetCard.mp hs).2]
  exact Nat.le_of_lt_succ (mem_range.mp hk)

private def received {n : ℕ} (x : Fin n → Fin 2) (s : Finset (Fin n)) (i : Fin n) : Fin 2 :=
  if i ∈ s then x i + 1 else x i

private theorem differences {n : ℕ} (x : Fin n → Fin 2) (s : Finset (Fin n)) :
    (univ.filter fun i => x i ≠ received x s i) = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [received, hi]

/-- Puncture the first coordinate and inject each codeword together with up to
`r` flipped coordinates into the space of received words of length `n`. -/
public theorem punctured_sphere_bound {n d r : ℕ} (gap : 2 * r + 1 < d)
    (C : Finset (Fin (n + 1) → Fin 2)) (hC : BinaryCode.IsCode d C) :
    C.card * (∑ k ∈ range (r + 1), n.choose k) ≤ 2 ^ n := by
  let channel := fun p : C × errors n r => received (Fin.tail p.1.val) p.2.val
  have inj : Function.Injective channel := by
    rintro ⟨x, s⟩ ⟨y, t⟩ he
    change received (Fin.tail x.val) s.val = received (Fin.tail y.val) t.val at he
    have hxy : x = y := by
      by_contra hn
      have hmin := hC _ x.property _ y.property (fun e => hn (Subtype.ext e))
      have left : hammingDist (Fin.tail x.val) (received (Fin.tail x.val) s.val) ≤ r := by
        simpa only [hammingDist, differences] using error_size s.property
      have right : hammingDist (Fin.tail y.val) (received (Fin.tail y.val) t.val) ≤ r := by
        simpa only [hammingDist, differences] using error_size t.property
      rw [← he, hammingDist_comm] at right
      have tri := hammingDist_triangle (Fin.tail x.val) (received (Fin.tail x.val) s.val) (Fin.tail y.val)
      have lost : hammingDist x.val y.val ≤ 1 + hammingDist (Fin.tail x.val) (Fin.tail y.val) := by
        unfold hammingDist
        rw [Fin.card_filter_univ_succ']
        apply Nat.add_le_add
        · split <;> decide
        · apply card_le_card
          intro i hi
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      omega
    subst y
    refine Prod.ext (by rfl) ?_
    apply Subtype.ext
    calc s.val = _ := (differences (Fin.tail x.val) s.val).symm
         _ = _ := by rw [he]
         _ = t.val := differences (Fin.tail x.val) t.val
  simpa only [Fintype.card_prod, Fintype.card_coe, errors_card, Fintype.card_fun,
    Fintype.card_fin] using Fintype.card_le_of_injective channel inj

public theorem upper : BinaryCode.UpperBound 24 8 4096 := by
  intro C hC
  have h := punctured_sphere_bound (n := 23) (d := 8) (r := 3) (by decide) C hC
  have volume : ∑ k ∈ range (3 + 1), (23 : ℕ).choose k = 2048 := by decide
  rw [volume] at h
  omega

end LeapsInBounds.Proofs.BinaryCodeGolayPacking
