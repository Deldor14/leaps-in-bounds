module

public import LeapsInBounds.Proofs.BinaryCodeDelsarteOdd
import Mathlib.Tactic

/-! A local compatibility inequality for two distance shells of a binary code.
Combined with the odd Walsh inequalities it certifies the upper bound 340
for A(17,6) tabulated by Best, Brouwer, MacWilliams, Odlyzko and Sloane. -/

namespace LeapsInBounds.Proofs.BinaryCodeDelsarteMixedShell

open Finset BinaryCode BinaryCodeDelsarteOdd

/-- If the complements of words at distances `u` and `v` from a center
have total weight below the minimum distance, the two shells cannot
coexist. If two words in the second shell also violate the minimum
distance, a word in that shell consumes the entire first-shell allowance. -/
public theorem mixed_shell_le {m d u v b : ℕ} {C : Finset (Fin m → Fin 2)}
    (hC : IsCode d C) (x : Fin m → Fin 2) (huv : u ≠ v)
    (mixed : (m-u) + (m-v) < d) (single : 2*(m-v) < d)
    (cap : (C.filter (fun y => hammingDist x y = u)).card ≤ b) :
    (C.filter (fun y => hammingDist x y = u)).card +
      b * (C.filter (fun y => hammingDist x y = v)).card ≤ b := by
  classical
  by_cases hv : (C.filter (fun y => hammingDist x y = v)).Nonempty
  · obtain ⟨z,hz⟩ := hv
    obtain ⟨hzC,hzv⟩ := mem_filter.mp hz
    have empty : C.filter (fun y => hammingDist x y = u) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro y hyC hyu
      have hyz : y ≠ z := fun eq => huv (hyu ▸ eq ▸ hzv)
      have hd := hC y hyC z hzC hyz
      have h := hammingDist_le_add_compl_bitWeight (xorWord x y) (xorWord x z)
      rw [hammingDist_xorWord, bitWeight_xorWord, bitWeight_xorWord, hyu, hzv] at h
      omega
    have sub : C.filter (fun y => hammingDist x y = v) ⊆
        C.filter (fun y => 2 * (m - hammingDist x y) < d) := by
      intro y hy
      obtain ⟨hyC,hyv⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyC, hyv ▸ single⟩
    have one := (card_le_card sub).trans (card_high_dist_le_one hC x)
    simpa [empty] using Nat.mul_le_mul_left b one
  · simpa [not_nonempty_iff_eq_empty.mp hv] using cap

/-- The weighted allowance for the distance-14 and distance-16 shells
closes the gap between the ordinary Delsarte bound and the tabulated 340. -/
public theorem upper_17_6 : UpperBound 17 6 340 := by
  classical
  intro D hD
  by_contra! h
  obtain ⟨E,hsize,hE,evenE⟩ := exists_evenDist_code_eq_card (n := 16) (e := 3) (by decide) hD
  obtain ⟨C,hsub,card⟩ := exists_subset_card_eq (show 341 ≤ E.card by omega)
  have hC : IsCode 6 C := fun x hx y hy => hE x (hsub hx) y (hsub hy)
  have evenC := fun x (hx : x ∈ C) y (hy : y ∈ C) => evenE x (hsub hx) y (hsub hy)
  let p : List ℕ := [0,5,5,1,1]
  let P := fastEvalKrawPoly 17 p
  let gain (w : ℕ) : ℤ := (if w = 14 then 256 else 0) + (if w = 16 then 1280 else 0)
  have row (x : Fin 17 → Fin 2) : ∑ y ∈ C, gain (hammingDist x y) ≤ 1280 := by
    have value : cwRJ 17 6 14 = 5 := by rw [← fastCW28_eq]; decide
    have cap := card_shell_le_cwRJ hC x 14
    rw [value] at cap
    have mixed := mixed_shell_le (u := 14) (v := 16) hC x (by decide) (by decide) (by decide) cap
    have lifted : ((C.filter (fun y => hammingDist x y = 14)).card : ℤ) +
        5 * ((C.filter (fun y => hammingDist x y = 16)).card : ℤ) ≤ 5 := by exact_mod_cast mixed
    simp only [gain, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    linarith
  have total := sum_le_sum (s := C) (fun x _ => row x)
  have away : ∀ i : Fin 18, 6 ≤ i.val → i.val % 2 = 0 →
      15 + (P i.val - gain i.val) ≤ 0 := by decide
  have upper := radial_pair_upper (n := 16) (e := 3) 15 (fun w => P w - gain w) C hC evenC away
  have lower := odd_polynomial_lower C (show C.card % 2 = 1 by simp [card]) p
  simp_rw [← fastEvalKrawPoly_eq] at lower
  change P 0 ≤ ∑ x ∈ C, ∑ y ∈ C, P (hammingDist x y) at lower
  have diag : P 0 = 3825 := by decide
  have noGain : gain 0 = 0 := by decide
  simp only [sum_sub_distrib, card, diag, noGain] at upper
  simp only [sum_const, nsmul_eq_mul, card] at total
  rw [diag] at lower
  norm_num at upper total
  linarith only [upper, total, lower]

end LeapsInBounds.Proofs.BinaryCodeDelsarteMixedShell
