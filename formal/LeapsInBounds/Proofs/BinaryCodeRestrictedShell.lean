module

public import LeapsInBounds.Proofs.BinaryCodeDelsarteMixedShell
import Mathlib.Tactic

/-! Restrict a distance shell to the positions where a second word differs
from the center. In the tight case all other positions are constant across
the shell. The resulting constant-weight Johnson bound gives the classical
optimum A(21,8) = 512 together with the registry's checked construction. -/

namespace LeapsInBounds.Proofs.BinaryCodeRestrictedShell

open Finset BinaryCode BinaryCodeDelsarteOdd BinaryCodeDelsarteMixedShell

private def agree (a b : Fin 2) : Fin 2 := if a = b then 1 else 0

private theorem agree_sum {m : ℕ} (x y : Fin m → Fin 2) :
    (∑ i, (agree (x i) (y i)).val) + hammingDist x y = m := by
  rw [hammingDist_eq_sum_diffBit, ← sum_add_distrib]
  calc
    _ = ∑ _ : Fin m, 1 := sum_congr rfl fun i _ => by
      by_cases h : x i = y i <;> simp [agree, diffBit, h]
    _ = m := by simp

/-- If the sum of the two complement weights is at most the minimum
distance, a word in shell u agrees with the center only among the v
positions where the distinguished word z differs from it. Projecting
there preserves distances and leaves weight m-u. -/
public theorem card_shell_le_restricted {m d u v : ℕ} {C : Finset (Fin m → Fin 2)}
    (hC : IsCode d C) (x z : Fin m → Fin 2) (hz : z ∈ C)
    (hzv : hammingDist x z = v) (huv : u ≠ v) (tight : (m-u)+(m-v) ≤ d) :
    (C.filter (fun y => hammingDist x y = u)).card ≤ cwRJ v d (m-u) := by
  classical
  let V := univ.filter (fun i => x i ≠ z i)
  have sizeV : V.card = v := hzv
  let e : Fin v ≃ V := (Fintype.equivFinOfCardEq (by simpa using sizeV)).symm
  let S := C.filter (fun y => hammingDist x y = u)
  have outside (y : Fin m → Fin 2) (hy : y ∈ S) {i : Fin m} (hi : i ∉ V) :
      agree (x i) (y i) = 0 := by
    obtain ⟨hyC,hyu⟩ := mem_filter.mp hy
    have same : x i = z i := by simpa [V] using hi
    have sep := hC y hyC z hz (fun eq => huv (hyu ▸ eq ▸ hzv))
    have yz (j : Fin m) : diffBit y z j + 2 * (if x j = y j ∧ x j = z j then 1 else 0) =
        (agree (x j) (y j)).val + (agree (x j) (z j)).val := by
      have t : ∀ a b c : Fin 2, (if b ≠ c then 1 else 0 : ℕ) +
          2 * (if a = b ∧ a = c then 1 else 0) = (agree a b).val + (agree a c).val := by decide
      exact t (x j) (y j) (z j)
    have sum := sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun j _ => yz j)
    simp only [sum_add_distrib, ← mul_sum, ← hammingDist_eq_sum_diffBit] at sum
    have sy := agree_sum x y
    have sz := agree_sum x z
    rw [hyu] at sy
    rw [hzv] at sz
    by_cases h : x i = y i
    · have one := single_le_sum (s := (univ : Finset (Fin m)))
          (f := fun j => if x j = y j ∧ x j = z j then (1:ℕ) else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
      simp only [ite_eq_left (And.intro h same)] at one
      omega
    · simp [agree, h]
  have trim (g : Fin m → ℕ) (hg : ∀ i, i ∉ V → g i = 0) :
      ∑ j : Fin v, g (e j) = ∑ i, g i := by
    calc
      _ = ∑ j : V, g j := Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∑ i ∈ V, g i := sum_coe_sort V g
      _ = _ := sum_subset (subset_univ V) fun i _ hi => hg i hi
  let f (y : Fin m → Fin 2) (j : Fin v) := agree (x (e j)) (y (e j))
  have iso (y : Fin m → Fin 2) (hy : y ∈ S) (t : Fin m → Fin 2) (ht : t ∈ S) :
      hammingDist (f y) (f t) = hammingDist y t := by
    let g (i : Fin m) : ℕ := if agree (x i) (y i) ≠ agree (x i) (t i) then 1 else 0
    rw [hammingDist_eq_sum_diffBit, hammingDist_eq_sum_diffBit]
    change (∑ j : Fin v, g (e j)) = _
    rw [trim g (fun i hi => by simp [g, outside y hy hi, outside t ht hi])]
    apply sum_congr rfl
    intro i _
    have bit : ∀ a b c : Fin 2, (if agree a b ≠ agree a c then 1 else 0 : ℕ) =
        (if b ≠ c then 1 else 0) := by decide
    exact bit (x i) (y i) (t i)
  have inject : Set.InjOn f ↑S := by
    intro y hy t ht eq
    exact hammingDist_eq_zero.mp (by rw [← iso y hy t ht, eq, hammingDist_self])
  change S.card ≤ _
  rw [← card_image_of_injOn inject]
  apply cwUpperBound_cwRJ
  constructor
  · intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    change (∑ j : Fin v, (agree (x (e j)) (y (e j))).val) = m-u
    rw [trim (fun i => (agree (x i) (y i)).val) (fun i hi => by simp [outside y hy hi])]
    have sy := agree_sum x y
    rw [(mem_filter.mp hy).2] at sy
    omega
  · intro w hw t ht hwt
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    rw [iso y hy z hz]
    exact hC y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 (fun eq => hwt (congrArg f eq))


/-- The distance-16, 18 and 20 shells around a center compete for a total
allowance of 21. A distance-18 word restricts the distance-16 shell to 18
coordinates, where its constant-weight bound is 14. -/
public theorem shell_allowance_21 {C : Finset (Fin 21 → Fin 2)}
    (hC : IsCode 8 C) (x : Fin 21 → Fin 2) :
    (C.filter (fun y => hammingDist x y = 16)).card +
      7 * (C.filter (fun y => hammingDist x y = 18)).card +
      21 * (C.filter (fun y => hammingDist x y = 20)).card ≤ 21 := by
  have cap16 := card_shell_le_cwRJ hC x 16
  have cap18 := card_shell_le_cwRJ hC x 18
  have a : cwRJ 21 8 16 = 21 := by rw [← fastCW28_eq]; decide
  have b : cwRJ 21 8 18 = 1 := by rw [← fastCW28_eq]; decide
  rw [a] at cap16
  rw [b] at cap18
  have outer := mixed_shell_le (u := 16) (v := 20) hC x (by decide) (by decide) (by decide) cap16
  have tails := mixed_shell_le (u := 18) (v := 20) hC x (by decide) (by decide) (by decide) cap18
  by_cases hn : (C.filter (fun y => hammingDist x y = 18)).Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨hzC,hz18⟩ := mem_filter.mp hz
    have r := card_shell_le_restricted (u := 16) hC x z hzC hz18 (by decide) (by decide)
    have rc : cwRJ 18 8 (21-16) = 14 := by rw [← fastCW28_eq]; decide
    rw [rc] at r
    have pos := card_pos.mpr (show (C.filter (fun y => hammingDist x y = 18)).Nonempty from
      ⟨z,mem_filter.mpr ⟨hzC,hz18⟩⟩)
    omega
  · simpa [not_nonempty_iff_eq_empty.mp hn] using outer

/-- Best et al.'s upper bound, matching the registered 512-word construction. -/
public theorem upper_21_8 : UpperBound 21 8 512 := by
  classical
  intro D hD
  by_contra! h
  obtain ⟨E,hsize,hE,evenE⟩ := exists_evenDist_code_eq_card (n := 20) (e := 4) (by decide) hD
  obtain ⟨C,hsub,card⟩ := exists_subset_card_eq (show 513 ≤ E.card by omega)
  have hC : IsCode 8 C := fun x hx y hy => hE x (hsub hx) y (hsub hy)
  have evenC := fun x (hx : x ∈ C) y (hy : y ∈ C) => evenE x (hsub hx) y (hsub hy)
  let p : List ℕ := [0,80,53,11,8]
  let P := fastEvalKrawPoly 21 p
  let gain (w : ℕ) : ℤ := (if w = 16 then 1280 else 0) +
    (if w = 18 then 8960 else 0) + (if w = 20 then 26880 else 0)
  have row (x : Fin 21 → Fin 2) : ∑ y ∈ C, gain (hammingDist x y) ≤ 26880 := by
    have lifted : ((C.filter (fun y => hammingDist x y = 16)).card : ℤ) +
        7*((C.filter (fun y => hammingDist x y = 18)).card : ℤ) +
        21*((C.filter (fun y => hammingDist x y = 20)).card : ℤ) ≤ 21 := by
      exact_mod_cast shell_allowance_21 hC x
    simp only [gain, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    linarith
  have total := sum_le_sum (s := C) (fun x _ => row x)
  have away : ∀ i : Fin 22, 8 ≤ i.val → i.val % 2 = 0 →
      200 + (P i.val - gain i.val) ≤ 0 := by decide
  have upper := radial_pair_upper (n := 20) (e := 4) 200 (fun w => P w - gain w) C hC evenC away
  have lower := odd_polynomial_lower C (show C.card % 2 = 1 by simp [card]) p
  simp_rw [← fastEvalKrawPoly_eq] at lower
  change P 0 ≤ ∑ x ∈ C, ∑ y ∈ C, P (hammingDist x y) at lower
  have diag : P 0 = 75320 := by decide
  have noGain : gain 0 = 0 := by decide
  simp only [sum_sub_distrib, card, diag, noGain] at upper
  simp only [sum_const, nsmul_eq_mul, card] at total
  rw [diag] at lower
  norm_num at upper total
  linarith only [upper,total,lower]

end LeapsInBounds.Proofs.BinaryCodeRestrictedShell
