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
public theorem card_shell_le_restricted_of_cw {m d u v b : ℕ} {C : Finset (Fin m → Fin 2)}
    (hC : IsCode d C) (x z : Fin m → Fin 2) (hz : z ∈ C)
    (hzv : hammingDist x z = v) (huv : u ≠ v) (tight : (m-u)+(m-v) ≤ d)
    (bound : CWUpperBound v (m-u) d b) :
    (C.filter (fun y => hammingDist x y = u)).card ≤ b := by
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
  apply bound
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


/-- Use the registry's recursive Johnson bound on the restricted coordinates. -/
public theorem card_shell_le_restricted {m d u v : ℕ} {C : Finset (Fin m → Fin 2)}
    (hC : IsCode d C) (x z : Fin m → Fin 2) (hz : z ∈ C)
    (hzv : hammingDist x z = v) (huv : u ≠ v) (tight : (m-u)+(m-v) ≤ d) :
    (C.filter (fun y => hammingDist x y = u)).card ≤ cwRJ v d (m-u) := by
  exact card_shell_le_restricted_of_cw hC x z hz hzv huv tight (cwUpperBound_cwRJ _ _ _)

/-- If the middle shell is nonempty, its unique word restricts the inner
shell. A word in the outer shell excludes the other two shells entirely. -/
public theorem three_shell_allowance_of_bounds {m d u v t cap loss : ℕ} {C : Finset (Fin m → Fin 2)}
    (hC : IsCode d C) (x : Fin m → Fin 2) (hut : u ≠ t) (hvt : v ≠ t)
    (ut : (m-u)+(m-t) < d)
    (vt : (m-v)+(m-t) < d) (single : 2*(m-t) < d)
    (capU : (C.filter (fun y => hammingDist x y = u)).card ≤ cap)
    (capV : (C.filter (fun y => hammingDist x y = v)).card ≤ 1)
    (reduced : ∀ z ∈ C, hammingDist x z = v →
      (C.filter (fun y => hammingDist x y = u)).card + loss ≤ cap) :
    (C.filter (fun y => hammingDist x y = u)).card +
      loss * (C.filter (fun y => hammingDist x y = v)).card +
      cap * (C.filter (fun y => hammingDist x y = t)).card ≤ cap := by
  have outer := mixed_shell_le hC x hut ut single capU
  have tails := mixed_shell_le hC x hvt vt single capV
  by_cases hn : (C.filter (fun y => hammingDist x y = v)).Nonempty
  · have pos := card_pos.mpr hn
    obtain ⟨z,hz⟩ := hn
    obtain ⟨hzC,hzv⟩ := mem_filter.mp hz
    have r := reduced z hzC hzv
    have one : (C.filter (fun y => hammingDist x y = v)).card = 1 := by omega
    have zero : (C.filter (fun y => hammingDist x y = t)).card = 0 := by omega
    rw [one, zero, mul_one, mul_zero, add_zero]
    omega
  · simpa [not_nonempty_iff_eq_empty.mp hn] using outer

/-- Use recursive Johnson bounds for both the original and restricted shells. -/
public theorem three_shell_allowance {m d u v t cap loss : ℕ} {C : Finset (Fin m → Fin 2)}
    (hC : IsCode d C) (x : Fin m → Fin 2) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (restrict : (m-u)+(m-v) ≤ d) (ut : (m-u)+(m-t) < d)
    (vt : (m-v)+(m-t) < d) (single : 2*(m-t) < d)
    (base : cwRJ m d u ≤ cap) (mid : cwRJ m d v ≤ 1) (reduced : cwRJ v d (m-u) + loss ≤ cap) :
    (C.filter (fun y => hammingDist x y = u)).card +
      loss * (C.filter (fun y => hammingDist x y = v)).card +
      cap * (C.filter (fun y => hammingDist x y = t)).card ≤ cap := by
  apply three_shell_allowance_of_bounds hC x hut hvt ut vt single
    ((card_shell_le_cwRJ hC x u).trans base) ((card_shell_le_cwRJ hC x v).trans mid)
  intro z hz hzv
  exact (Nat.add_le_add_right (card_shell_le_restricted hC x z hz hzv huv restrict) loss).trans reduced

/-- At length 21 the distance-18 shell restricts distance-16 neighbors to
18 coordinates, where their constant-weight bound is 14. -/
public theorem shell_allowance_21 {C : Finset (Fin 21 → Fin 2)}
    (hC : IsCode 8 C) (x : Fin 21 → Fin 2) :
    (C.filter (fun y => hammingDist x y = 16)).card +
      7 * (C.filter (fun y => hammingDist x y = 18)).card +
      21 * (C.filter (fun y => hammingDist x y = 20)).card ≤ 21 := by
  apply three_shell_allowance hC x
  all_goals first | (rw [← fastCW28_eq]; decide) | decide

/-- Apply an integer Delsarte polynomial to a code with a weighted
allowance for two shells and a set of outer distances. The final strict inequality can use the odd Walsh
bound or the shared Walsh weight for a size congruent to two modulo four. -/
public theorem upper_of_weighted_shells {n e k a b u v cap loss : ℕ}
    (tail : ℕ → Prop) [DecidablePred tail] (p : List ℕ)
    (he : 1 ≤ e) (hu : 0 < u) (hv : 0 < v) (ht : ¬ tail 0)
    (allowance : ∀ (C : Finset (Fin (n+1) → Fin 2)), IsCode (2*e) C → ∀ x,
      (C.filter (fun y => hammingDist x y = u)).card +
      loss*(C.filter (fun y => hammingDist x y = v)).card +
      cap*(C.filter (fun y => tail (hammingDist x y))).card ≤ cap)
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      (a:ℤ) + fastEvalKrawPoly (n+1) p i.val ≤
        (if i.val = u then (b:ℤ) else 0) + (if i.val = v then (loss:ℤ)*b else 0) +
        (if tail i.val then (cap:ℤ)*b else 0))
    (cut :
      ((k+1)%2=1 ∧ ((k:ℤ)+1)*((a:ℤ) + fastEvalKrawPoly (n+1) p 0 + cap*b) <
        ((k:ℤ)+1)*(((k:ℤ)+1)*a) + fastEvalKrawPoly (n+1) p 0) ∨
      ((k+1)%4=2 ∧ ∀ w : Fin (n+2), ((k:ℤ)+1)*((a:ℤ) + fastEvalKrawPoly (n+1) p 0 + cap*b) <
        ((k:ℤ)+1)*(((k:ℤ)+1)*a) + 2*(fastEvalKrawPoly (n+1) p 0 + fastEvalKrawPoly (n+1) p w.val))) :
    UpperBound (n+1) (2*e) k := by
  classical
  intro D hD
  by_contra! h
  obtain ⟨E,hsize,hE,evenE⟩ := exists_evenDist_code_eq_card he hD
  obtain ⟨C,hsub,card⟩ := exists_subset_card_eq (show k+1 ≤ E.card by omega)
  have hC : IsCode (2*e) C := fun x hx y hy => hE x (hsub hx) y (hsub hy)
  have evenC := fun x (hx : x ∈ C) y (hy : y ∈ C) => evenE x (hsub hx) y (hsub hy)
  let P := fastEvalKrawPoly (n+1) p
  let gain (w : ℕ) : ℤ := (if w = u then (b:ℤ) else 0) +
    (if w = v then (loss:ℤ)*b else 0) + (if tail w then (cap:ℤ)*b else 0)
  have row (x : Fin (n+1) → Fin 2) : ∑ y ∈ C, gain (hammingDist x y) ≤ (cap:ℤ)*b := by
    have lifted : ((C.filter (fun y => hammingDist x y = u)).card : ℤ) +
        loss*((C.filter (fun y => hammingDist x y = v)).card : ℤ) +
        cap*((C.filter (fun y => tail (hammingDist x y))).card : ℤ) ≤ cap := by
      exact_mod_cast allowance C hC x
    simp only [gain, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right lifted (show 0 ≤ (b:ℤ) by positivity)]
  have total := sum_le_sum (s := C) (fun x _ => row x)
  have upper := radial_pair_upper (n := n) (e := e) a (fun w => P w - gain w) C hC evenC
    (by
      intro i hi heven
      have off := away i hi heven
      change (a:ℤ) + P i.val ≤ gain i.val at off
      linarith only [off])
  have noGain : gain 0 = 0 := by simp [gain, Nat.ne_of_lt hu, Nat.ne_of_lt hv, ht]
  simp only [sum_sub_distrib, card, Nat.cast_add, Nat.cast_one, noGain, sub_zero] at upper
  simp only [sum_const, nsmul_eq_mul, card, Nat.cast_add, Nat.cast_one] at total
  dsimp only [P] at upper
  rcases cut with ⟨size,test⟩ | ⟨size,test⟩
  · have lower := odd_polynomial_lower C (card ▸ size) p
    simp_rw [← fastEvalKrawPoly_eq] at lower
    linarith only [upper,total,lower,test]
  · obtain ⟨w,lower⟩ := BinaryCodeDelsarteModFour.polynomial_lower C (card ▸ size) p
    simp_rw [← fastEvalKrawPoly_eq] at lower
    linarith only [upper,total,lower,test w]

/-- Apply an integer Delsarte polynomial to a code with a weighted
three-shell allowance. The final strict inequality can use the odd Walsh
bound or the shared Walsh weight for a size congruent to two modulo four. -/
public theorem upper_of_three_shells {n e k a b u v t cap loss : ℕ} (p : List ℕ)
    (he : 1 ≤ e) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (allowance : ∀ (C : Finset (Fin (n+1) → Fin 2)), IsCode (2*e) C → ∀ x,
      (C.filter (fun y => hammingDist x y = u)).card +
      loss*(C.filter (fun y => hammingDist x y = v)).card +
      cap*(C.filter (fun y => hammingDist x y = t)).card ≤ cap)
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      (a:ℤ) + fastEvalKrawPoly (n+1) p i.val ≤
        (if i.val = u then (b:ℤ) else 0) + (if i.val = v then (loss:ℤ)*b else 0) +
        (if i.val = t then (cap:ℤ)*b else 0))
    (cut :
      ((k+1)%2=1 ∧ ((k:ℤ)+1)*((a:ℤ) + fastEvalKrawPoly (n+1) p 0 + cap*b) <
        ((k:ℤ)+1)*(((k:ℤ)+1)*a) + fastEvalKrawPoly (n+1) p 0) ∨
      ((k+1)%4=2 ∧ ∀ w : Fin (n+2), ((k:ℤ)+1)*((a:ℤ) + fastEvalKrawPoly (n+1) p 0 + cap*b) <
        ((k:ℤ)+1)*(((k:ℤ)+1)*a) + 2*(fastEvalKrawPoly (n+1) p 0 + fastEvalKrawPoly (n+1) p w.val))) :
    UpperBound (n+1) (2*e) k :=
  upper_of_weighted_shells (fun w => w = t) p he hu hv (Nat.ne_of_lt ht) allowance away cut

/-- Best et al.'s upper bound, matching the registered 512-word construction. -/
public theorem upper_21_8 : UpperBound 21 8 512 := by
  apply upper_of_three_shells (n := 20) (e := 4) (a := 200) (b := 1280)
    (u := 16) (v := 18) (t := 20) (cap := 21) (loss := 7) [0,80,53,11,8]
  all_goals first | exact fun _ hC x => shell_allowance_21 hC x | decide

/-- A distance-22 word reduces the distance-20 shell cap from 30 to 22.
The modulo-four test excludes 5,558, recovering the 2001 bound. -/
public theorem upper_25_8 : UpperBound 25 8 5557 := by
  apply upper_of_three_shells (n := 24) (e := 4) (a := 2520) (b := 122880)
    (u := 20) (v := 22) (t := 24) (cap := 30) (loss := 8)
    [0,420,420,105,105,15,15,0,0,0,0,0,0,0,0,0,0,0,0,15,15,105,105,420,420,0]
  all_goals try decide
  intro C hC x
  apply three_shell_allowance hC x
  all_goals first | (rw [← fastCW28_eq]; decide) | decide

end LeapsInBounds.Proofs.BinaryCodeRestrictedShell
