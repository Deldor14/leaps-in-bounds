module

public import LeapsInBounds.Proofs.BinaryCodeDelsarteModFour
public import LeapsInBounds.Proofs.BinaryCodeNineFour
public import LeapsInBounds.Proofs.BinaryCodeShortening
import Mathlib.Tactic

/-! A local compatibility inequality for two distance shells of a binary code.
Combined with the odd Walsh inequalities it certifies classical upper bounds
tabulated by Best, Brouwer, MacWilliams, Odlyzko and Sloane. -/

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

/-- Sum a Delsarte polynomial with a local allowance for two incompatible
distance shells over all ordered pairs in an even-distance code. -/
public theorem mixed_polynomial_upper {n e a b cap u v : ℕ} (p : List ℕ)
    (C : Finset (Fin (n+1) → Fin 2)) (hC : IsCode (2*e) C)
    (evenC : ∀ x ∈ C, ∀ y ∈ C, hammingDist x y % 2 = 0)
    (huv : u ≠ v)
    (mixed : (n+1-u) + (n+1-v) < 2*e) (single : 2*(n+1-v) < 2*e)
    (shell : cwRJ (n+1) (2*e) u ≤ cap)
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      (a : ℤ) + fastEvalKrawPoly (n+1) p i.val ≤
        (if i.val = u then (b:ℤ) else 0) + (if i.val = v then (cap:ℤ)*b else 0))
    (hu : 0 < u) (hv : 0 < v)
    : (C.card:ℤ)*(C.card*(a:ℤ)) + (∑ x ∈ C, ∑ y ∈ C,
        fastEvalKrawPoly (n+1) p (hammingDist x y)) ≤
      C.card*((a:ℤ) + fastEvalKrawPoly (n+1) p 0 + cap*b) := by
  classical
  let P := fastEvalKrawPoly (n+1) p
  let gain (w : ℕ) : ℤ := (if w = u then (b:ℤ) else 0) + (if w = v then (cap:ℤ)*b else 0)
  have row (x : Fin (n+1) → Fin 2) : ∑ y ∈ C, gain (hammingDist x y) ≤ (cap:ℤ)*b := by
    have counts := mixed_shell_le hC x huv mixed single ((card_shell_le_cwRJ hC x u).trans shell)
    have lifted : ((C.filter (fun y => hammingDist x y = u)).card : ℤ) +
        cap * ((C.filter (fun y => hammingDist x y = v)).card : ℤ) ≤ cap := by exact_mod_cast counts
    simp only [gain, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right lifted (show 0 ≤ (b:ℤ) by positivity)]
  have total := sum_le_sum (s := C) (fun x _ => row x)
  have upper := radial_pair_upper (n := n) (e := e) a (fun w => P w - gain w) C hC evenC
    (by
      intro i hi heven
      have h := away i hi heven
      change (a:ℤ) + P i.val ≤ gain i.val at h
      linarith only [h])
  have noGain : gain 0 = 0 := by simp [gain, Nat.ne_of_lt hu, Nat.ne_of_lt hv]
  simp only [sum_sub_distrib, noGain, sub_zero] at upper
  simp only [sum_const, nsmul_eq_mul] at total
  change (C.card:ℤ)*(C.card*(a:ℤ)) + (∑ x ∈ C, ∑ y ∈ C, P (hammingDist x y)) ≤
      C.card*((a:ℤ) + P 0 + cap*b)
  linarith only [upper,total]

/-- A Delsarte polynomial may exceed zero in two incompatible shells.
The per-center allowance is the same when the first shell fills to its cap
or when the second contains one word. An odd subcode of size `k+1` then
tests an upper bound `k` without any assumption on the size of the full code. -/
public theorem upper_of_mixed_shell {n e k a b cap u v : ℕ} (p : List ℕ)
    (he : 1 ≤ e) (odd : (k+1) % 2 = 1) (huv : u ≠ v)
    (mixed : (n+1-u) + (n+1-v) < 2*e) (single : 2*(n+1-v) < 2*e)
    (shell : cwRJ (n+1) (2*e) u ≤ cap)
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      (a : ℤ) + fastEvalKrawPoly (n+1) p i.val ≤
        (if i.val = u then (b:ℤ) else 0) + (if i.val = v then (cap:ℤ)*b else 0))
    (hu : 0 < u) (hv : 0 < v)
    (cut : ((k:ℤ)+1)*((a:ℤ) + fastEvalKrawPoly (n+1) p 0 + cap*b) <
      ((k:ℤ)+1)*(((k:ℤ)+1)*a) + fastEvalKrawPoly (n+1) p 0) :
    UpperBound (n+1) (2*e) k := by
  classical
  intro D hD
  by_contra! h
  obtain ⟨E,hsize,hE,evenE⟩ := exists_evenDist_code_eq_card he hD
  obtain ⟨C,hsub,card⟩ := exists_subset_card_eq (show k+1 ≤ E.card by omega)
  have hC : IsCode (2*e) C := fun x hx y hy => hE x (hsub hx) y (hsub hy)
  have evenC := fun x (hx : x ∈ C) y (hy : y ∈ C) => evenE x (hsub hx) y (hsub hy)
  have upper := mixed_polynomial_upper p C hC evenC huv mixed single shell away hu hv
  have lower := odd_polynomial_lower C (card ▸ odd) p
  simp_rw [← fastEvalKrawPoly_eq] at lower
  simp only [card, Nat.cast_add, Nat.cast_one] at upper
  linarith only [upper,lower,cut]

/-- Use the common Walsh weight for a subcode of size two modulo four. -/
public theorem upper_of_mixed_shell_mod_four {n e k a b cap u v : ℕ} (p : List ℕ)
    (he : 1 ≤ e) (size : (k+1) % 4 = 2) (huv : u ≠ v)
    (mixed : (n+1-u) + (n+1-v) < 2*e) (single : 2*(n+1-v) < 2*e)
    (shell : cwRJ (n+1) (2*e) u ≤ cap)
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      (a : ℤ) + fastEvalKrawPoly (n+1) p i.val ≤
        (if i.val = u then (b:ℤ) else 0) + (if i.val = v then (cap:ℤ)*b else 0))
    (hu : 0 < u) (hv : 0 < v)
    (cut : ∀ w : Fin (n+2), ((k:ℤ)+1)*((a:ℤ) + fastEvalKrawPoly (n+1) p 0 + cap*b) <
      ((k:ℤ)+1)*(((k:ℤ)+1)*a) + 2*(fastEvalKrawPoly (n+1) p 0 + fastEvalKrawPoly (n+1) p w.val)) :
    UpperBound (n+1) (2*e) k := by
  classical
  intro D hD
  by_contra! h
  obtain ⟨E,hsize,hE,evenE⟩ := exists_evenDist_code_eq_card he hD
  obtain ⟨C,hsub,card⟩ := exists_subset_card_eq (show k+1 ≤ E.card by omega)
  have hC : IsCode (2*e) C := fun x hx y hy => hE x (hsub hx) y (hsub hy)
  have evenC := fun x (hx : x ∈ C) y (hy : y ∈ C) => evenE x (hsub hx) y (hsub hy)
  have upper := mixed_polynomial_upper p C hC evenC huv mixed single shell away hu hv
  obtain ⟨w,lower⟩ := BinaryCodeDelsarteModFour.polynomial_lower C (card ▸ size) p
  simp_rw [← fastEvalKrawPoly_eq] at lower
  simp only [card, Nat.cast_add, Nat.cast_one] at upper
  linarith only [upper,lower,cut w]

/-- The weighted allowance for the distance-14 and distance-16 shells
closes the gap between the ordinary Delsarte bound and the tabulated 340. -/
public theorem upper_17_6 : UpperBound 17 6 340 := by
  apply upper_of_mixed_shell (n := 16) (e := 3) (a := 15) (b := 256) (cap := 5)
    (u := 14) (v := 16) [0,5,5,1,1]
  all_goals first | (rw [← fastCW28_eq]; decide) | decide

/-- Splitting by the first bit bounds each length-17 fiber by 340.
This recovers the historical bound 680 tabulated by Best et al. -/
public theorem upper_18_6 : UpperBound 18 6 680 :=
  BinaryCodeShortening.upper_of_shortening upper_17_6

/-- The four-word distance-10 shell and the singleton distance-12 shell
give the classical upper bound matching the size of the Nadler code. -/
public theorem upper_13_6 : UpperBound 13 6 32 := by
  apply upper_of_mixed_shell (n := 12) (e := 3) (a := 5) (b := 16) (cap := 4)
    (u := 10) (v := 12) [0,1,1]
  all_goals first | (rw [← fastCW28_eq]; decide) | decide

/-- At length 21, a word in the distance-20 shell rules out all seven
possible distance-18 neighbors. The resulting bound is the one in Best et al. -/
public theorem upper_21_6 : UpperBound 21 6 4096 := by
  apply upper_of_mixed_shell (n := 20) (e := 3) (a := 35) (b := 4096) (cap := 7)
    (u := 18) (v := 20) [0,15,15,5,5,1,1]
  all_goals first | (rw [← fastCW28_eq]; decide) | decide

/-- The distance-24 and distance-26 shells are incompatible. Symmetrizing the
polynomial across degrees t and 27-t lets the modulo-four bound rule out
157,286 words, certifying the bound of Mounits, Etzion and Litsyn (2002). -/
public theorem upper_27_6 : UpperBound 27 6 157285 := by
  apply upper_of_mixed_shell_mod_four (n := 26) (e := 3) (a := 9720) (b := 28311552) (cap := 9)
    (u := 24) (v := 26) [0,2520,2520,1134,1134,405,405,90,90,0,0,0,0,9,9,0,0,0,0,90,90,405,405,1134,1134,2520,2520,0]
  all_goals first | (rw [← fastCW28_eq]; decide) | decide

/-- The distance-22 and distance-24 shells are incompatible. Their mixed
allowance and the common Walsh weight exclude 9,674 words. -/
public theorem upper_26_8 : UpperBound 26 8 9673 := by
  apply upper_of_mixed_shell_mod_four (n := 25) (e := 4) (a := 15120) (b := 1703936) (cap := 6)
    (u := 22) (v := 24) [0,3888,2520,1050,630,168,90,0,0,0,0,3,0,0,0,3,0,0,0,0,90,168,630,1050,2520,3888,0]
  all_goals first | (rw [← fastCW28_eq]; decide) | decide

/-- The two first-bit fibers each have at most 40 words by the checked
length-10 bound. This recovers the historical bound 80 of Best et al. -/
public theorem upper_11_4 : UpperBound 11 4 80 :=
  BinaryCodeShortening.upper_of_shortening BinaryCodeNineFour.upper_10

end LeapsInBounds.Proofs.BinaryCodeDelsarteMixedShell
