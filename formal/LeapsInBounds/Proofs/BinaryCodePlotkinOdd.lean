module

public import LeapsInBounds.Statements.BinaryCode
import LeapsInBounds.Proofs.BinaryCodePlotkin
import Mathlib.Tactic

/-!
The binary Plotkin bound with an odd number of rows. A column in 2k+1
binary words separates at most k(k+1) unordered pairs. If that many words
would violate the minimum distance, larger codes are excluded by taking
a subset. The known parameter values are tabulated by Best et al. (1976).
-/

namespace LeapsInBounds.Proofs.BinaryCodePlotkinOdd

open Finset BinaryCodePlotkin

private theorem balanced (a b k : ℕ) (h : a + b = 2 * k + 1) :
    k ^ 2 + (k + 1) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  zify at h ⊢
  have hb : (b : ℤ) = 2 * k + 1 - a := by omega
  rw [hb]
  by_cases ha : (a : ℤ) ≤ k
  · nlinarith [mul_nonneg (by omega : 0 ≤ (k : ℤ) - a) (by omega : 0 ≤ (k : ℤ) + 1 - a)]
  · nlinarith [mul_nonneg (by omega : 0 ≤ (a : ℤ) - k) (by omega : 0 ≤ (a : ℤ) - k - 1)]

/-- Exclude a subcode of 2k+1 words by the exact maximum number of pairs
separated by one binary column. -/
public theorem upper_of_odd_cut {n d k : ℕ} (hk : 0 < k)
    (strict : n * (k + 1) < (2 * k + 1) * d) : BinaryCode.UpperBound n d (2 * k) := by
  intro C hC
  by_contra! h
  obtain ⟨S, sub, size⟩ := Finset.exists_subset_card_eq (show 2 * k + 1 ≤ C.card by omega)
  let T := ∑ x ∈ S, ∑ y ∈ S, hammingDist x y
  have lower : (2 * k + 1) * (2 * k) * d ≤ T := by
    have off : S.offDiag.card = (2 * k + 1) * (2 * k) := by
      rw [offDiag_card, size, Nat.mul_add, Nat.mul_one]; omega
    calc
      _ = S.offDiag.card • d := by rw [off]; rfl
      _ ≤ ∑ p ∈ S.offDiag, hammingDist p.1 p.2 := card_nsmul_le_sum _ _ _ fun p hp =>
        hC _ (sub (mem_offDiag.mp hp).1) _ (sub (mem_offDiag.mp hp).2.1) (mem_offDiag.mp hp).2.2
      _ = ∑ p ∈ S ×ˢ S, hammingDist p.1 p.2 := sum_offDiag_eq_sum_product S (fun _ _ => hammingDist_self _)
      _ = T := sum_product' ..
  have column (i : Fin n) : k ^ 2 + (k + 1) ^ 2 ≤
      ∑ a : Fin 2, (S.filter (fun x => x i = a)).card ^ 2 := by
    have total := card_eq_sum_card_fiberwise (s := S) (t := (univ : Finset (Fin 2)))
      (f := fun x => x i) (fun _ _ => mem_univ _)
    rw [size, Fin.sum_univ_two] at total
    rw [Fin.sum_univ_two]
    exact balanced _ _ _ total.symm
  have agree := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => column i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at agree
  have total := sum_sum_hammingDist_add_sum_sum_sq S (A := fun _ => univ) (fun _ _ _ => mem_univ _)
  change T + _ = _ at total
  rw [Fintype.card_fin, size] at total
  have budget := Nat.add_le_add lower agree
  rw [total] at budget
  have impossible := Nat.mul_lt_mul_of_pos_left strict (show 0 < 2 * k by omega)
  nlinarith only [budget, impossible]

public theorem upper_9_6 : BinaryCode.UpperBound 9 6 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_10_6 : BinaryCode.UpperBound 10 6 6 :=
  upper_of_odd_cut (k := 3) (by decide) (by decide)

public theorem upper_13_8 : BinaryCode.UpperBound 13 8 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

end LeapsInBounds.Proofs.BinaryCodePlotkinOdd
