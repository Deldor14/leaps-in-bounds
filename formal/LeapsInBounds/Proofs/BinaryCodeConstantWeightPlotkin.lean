module

public import LeapsInBounds.Proofs.BinaryCodeRestrictedShell
import Mathlib.Tactic

/-! A constant-weight Plotkin bound counts the ones in all columns.
An affine upper bound for the contribution of a column can be summed
because the total number of ones is fixed by the common word weight. -/

namespace LeapsInBounds.Proofs.BinaryCodeConstantWeightPlotkin

open Finset BinaryCode BinaryCodeDelsarteOdd BinaryCodeDelsarteMixedShell BinaryCodeRestrictedShell

private theorem sum_column_ones {n w : ℕ} (C : Finset (Fin n → Fin 2))
    (hw : ∀ x ∈ C, bitWeight x = w) :
    ∑ i : Fin n, (C.filter (fun x => x i = 1)).card = C.card*w := by
  calc
    _ = ∑ i : Fin n, ∑ x ∈ C, (x i).val := by
      apply sum_congr rfl
      intro i _
      rw [card_eq_sum_ones, sum_filter]
      apply sum_congr rfl
      intro x _
      rcases fin2_eq_zero_or_one (x i) with hx | hx <;> simp [hx]
    _ = ∑ x ∈ C, bitWeight x := sum_comm
    _ = _ := by simp [sum_congr rfl hw]

/-- To rule out k+1 words, enumerate only the possible column counts.
The intercept and slope are integers, so decreasing affine bounds also apply. -/
public theorem cw_of_column_line {n d w k : ℕ} (bias slope : ℤ)
    (col : ∀ i j : Fin (k+2), i.val+j.val=k+1 →
      2*(i.val:ℤ)*j.val ≤ bias+slope*j.val)
    (cut : (n:ℤ)*bias + slope*((k:ℤ)+1)*w < ((k:ℤ)+1)*k*d) :
    CWUpperBound n w d k := by
  classical
  intro E hE
  by_contra! h
  obtain ⟨C,hsub,card⟩ := exists_subset_card_eq (show k+1 ≤ E.card by omega)
  have hc : IsCode d C := fun x hx y hy => hE.2 x (hsub hx) y (hsub hy)
  let zero (i : Fin n) := (C.filter (fun x => x i = 0)).card
  let one (i : Fin n) := (C.filter (fun x => x i = 1)).card
  have partition (i : Fin n) : zero i + one i = k+1 := by
    have complement : C.filter (fun x => ¬ x i = 0) = C.filter (fun x => x i = 1) := by
      ext x
      rcases fin2_eq_zero_or_one (x i) with hx | hx <;> simp [hx]
    have eq := card_filter_add_card_filter_not (s := C) (fun x => x i = 0)
    rwa [complement, card] at eq
  have ones : ∑ i, one i = (k+1)*w := by
    simpa only [one, card] using sum_column_ones C (fun x hx => hE.1 x (hsub hx))
  have low := sum_hammingDist_ge_of_isCode hc
  have swap : (∑ x ∈ C, ∑ y ∈ C, hammingDist x y) =
      ∑ i : Fin n, 2 * zero i * one i := by
    simp_rw [hammingDist_eq_sum_diffBit]
    calc
      _ = ∑ x ∈ C, ∑ i : Fin n, ∑ y ∈ C, diffBit x y i := sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun i _ => coord_diff_sum_eq C i)
  rw [swap, card, Nat.add_sub_cancel] at low
  have lowZ : ((k:ℤ)+1)*k*d ≤ ∑ i : Fin n, 2*(zero i:ℤ)*one i := by exact_mod_cast low
  have onesZ : (∑ i, (one i:ℤ)) = ((k:ℤ)+1)*w := by exact_mod_cast ones
  have high := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    col ⟨zero i, by have := partition i; omega⟩ ⟨one i, by have := partition i; omega⟩ (partition i))
  change (∑ i : Fin n, 2*(zero i:ℤ)*one i) ≤ ∑ i, (bias + slope*one i) at high
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, onesZ] at high
  linarith only [lowZ,high,cut]

/-- Translation by the center embeds its distance-u shell into a
constant-weight code preserving all Hamming distances. -/
public theorem card_shell_of_cw {m d u b : ℕ} {C : Finset (Fin m → Fin 2)}
    (hC : IsCode d C) (x : Fin m → Fin 2) (bound : CWUpperBound m u d b) :
    (C.filter (fun y => hammingDist x y = u)).card ≤ b := by
  classical
  let S := C.filter (fun y => hammingDist x y = u)
  change S.card ≤ b
  rw [← card_image_of_injective S (xorWord_injective_left x)]
  apply bound
  constructor
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (bitWeight_xorWord x z).trans (mem_filter.mp hz).2
  · intro y hy z hz hne
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    rw [hammingDist_xorWord]
    exact hC s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 (fun eq => hne (congrArg (xorWord x) eq))

/-- At distance 12 the cap is seven. A distance-14 neighbor confines this
shell to 14 coordinates, reducing the cap to four. These two capacities
give the upper bound 37 of Best et al. -/
public theorem upper_17_8 : UpperBound 17 8 37 := by
  apply upper_of_three_shells (n := 16) (e := 4) (a := 14) (b := 32)
    (u := 12) (v := 14) (t := 16) (cap := 7) (loss := 3)
    [0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0]
  all_goals try decide
  intro C hC x
  apply three_shell_allowance_of_bounds hC x (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact card_shell_of_cw hC x (cw_of_column_line 60 (-6) (by decide) (by decide))
  · have h := card_shell_le_cwRJ hC x 14
    have cap : cwRJ 17 8 14 = 1 := by rw [← fastCW28_eq]; decide
    rwa [cap] at h
  · intro z hz hzv
    have small : CWUpperBound 14 5 8 4 := cw_of_column_line 4 4 (by decide) (by decide)
    have h := card_shell_le_restricted_of_cw (u := 12) hC x z hz hzv (by decide) (by decide) small
    omega

private theorem polynomial_nonneg {n : ℕ} (C : Finset (Fin n → Fin 2)) (p : List ℕ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, evalKrawPoly n p (hammingDist x y) := by
  unfold evalKrawPoly
  calc
    0 ≤ ∑ t ∈ range p.length, (p.getD t 0 : ℤ) *
        (∑ x ∈ C, ∑ y ∈ C, krawtchouk n t (hammingDist x y)) :=
      sum_nonneg fun t _ => mul_nonneg (by positivity) (sum_krawtchouk_pairs_nonneg C t)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm (s := range p.length) (t := C)]
      exact sum_congr rfl fun x _ => sum_comm

/-- For length 21 and distance 10, the constant-weight Plotkin bound
permits at most fifteen distance-14 neighbors. The shells at distances
16, 18 and 20 give the remaining terms of the Delsarte allowance. -/
public theorem upper_21_10 : UpperBound 21 10 55 := by
  classical
  intro D hD
  by_contra! h
  obtain ⟨E,hsize,hE,evenE⟩ := exists_evenDist_code_eq_card (n := 20) (e := 5) (by decide) hD
  obtain ⟨C,hsub,card⟩ := exists_subset_card_eq (show 56 ≤ E.card by omega)
  have hC : IsCode 10 C := fun x hx y hy => hE x (hsub hx) y (hsub hy)
  have evenC := fun x (hx : x ∈ C) y (hy : y ∈ C) => evenE x (hsub hx) y (hsub hy)
  let p : List ℕ := [0,105,37]
  let P := fastEvalKrawPoly 21 p
  let gain (w : ℕ) : ℤ := (if w = 14 then 48 else 0) + (if w = 16 then 960 else 0) +
    (if w = 18 then 3840 else 0) + (if w = 20 then 4560 else 0)
  have row (x : Fin 21 → Fin 2) : ∑ y ∈ C, gain (hammingDist x y) ≤ 4560 := by
    have cap14 : CWUpperBound 21 14 10 15 := cw_of_column_line 220 (-10) (by decide) (by decide)
    have b14 := card_shell_of_cw hC x cap14
    have b16 := card_shell_le_cwRJ hC x 16
    have b18 := card_shell_le_cwRJ hC x 18
    have val16 : cwRJ 21 10 16 = 4 := by rw [← fastCW28_eq]; decide
    have val18 : cwRJ 21 10 18 = 1 := by rw [← fastCW28_eq]; decide
    rw [val16] at b16
    rw [val18] at b18
    have a := mixed_shell_le (u := 14) (v := 20) hC x (by decide) (by decide) (by decide) b14
    have b := mixed_shell_le (u := 16) (v := 18) hC x (by decide) (by decide) (by decide) b16
    have c := mixed_shell_le (u := 16) (v := 20) hC x (by decide) (by decide) (by decide) b16
    have e := mixed_shell_le (u := 18) (v := 20) hC x (by decide) (by decide) (by decide) b18
    have budget : (C.filter (fun y => hammingDist x y = 14)).card * 48 +
        (C.filter (fun y => hammingDist x y = 16)).card * 960 +
        (C.filter (fun y => hammingDist x y = 18)).card * 3840 +
        (C.filter (fun y => hammingDist x y = 20)).card * 4560 ≤ 4560 := by
      let N (w : ℕ) := (C.filter (fun y => hammingDist x y = w)).card
      change N 14 + 15*N 20 ≤ 15 at a
      change N 16 + 4*N 18 ≤ 4 at b
      change N 16 + 4*N 20 ≤ 4 at c
      change N 18 + 1*N 20 ≤ 1 at e
      change N 14 * 48 + N 16 * 960 + N 18 * 3840 + N 20 * 4560 ≤ 4560
      by_cases last : N 20 = 0 <;> omega
    simp only [gain, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    exact_mod_cast budget
  have total := sum_le_sum (s := C) (fun x _ => row x)
  have away : ∀ i : Fin 22, 10 ≤ i.val → i.val % 2 = 0 →
      265 + (P i.val - gain i.val) ≤ 0 := by decide
  have upper := radial_pair_upper (n := 20) (e := 5) 265 (fun w => P w - gain w) C hC evenC away
  have lower := polynomial_nonneg C p
  simp_rw [← fastEvalKrawPoly_eq] at lower
  change 0 ≤ ∑ x ∈ C, ∑ y ∈ C, P (hammingDist x y) at lower
  have diag : P 0 = 9975 := by decide
  have noGain : gain 0 = 0 := by decide
  simp only [sum_sub_distrib, card, diag, noGain] at upper
  simp only [sum_const, nsmul_eq_mul, card] at total
  norm_num at upper total
  linarith only [upper,total,lower]

/-- Two mutually exclusive outer shells share the same allowance. A word
at the middle distance reduces the inner shell by restriction of coordinates. -/
public theorem two_outer_shell_allowance {m d u v s t cap loss small : ℕ}
    {C : Finset (Fin m → Fin 2)} (hC : IsCode d C) (x : Fin m → Fin 2)
    (huv : u < v) (hvs : v < s) (hst : s < t)
    (restrict : (m-u)+(m-v) ≤ d) (separate : (m-u)+(m-s) < d)
    (base : CWUpperBound m u d cap) (short : CWUpperBound v (m-u) d small)
    (reduction : small+loss ≤ cap) (mid : cwRJ m d v ≤ 1) (outer : cwRJ m d s ≤ 1) :
    (C.filter (fun y => hammingDist x y = u)).card +
      loss*(C.filter (fun y => hammingDist x y = v)).card +
      cap*(C.filter (fun y => hammingDist x y = s ∨ hammingDist x y = t)).card ≤ cap := by
  have bound (w : ℕ) (hw : w = s ∨ w = t) :
      (C.filter (fun y => hammingDist x y = u)).card +
      loss*(C.filter (fun y => hammingDist x y = v)).card +
      cap*(C.filter (fun y => hammingDist x y = w)).card ≤ cap := by
    apply three_shell_allowance_of_bounds hC x (by omega) (by omega) (by omega)
      (by omega) (by omega) (card_shell_of_cw hC x base) ((card_shell_le_cwRJ hC x v).trans mid)
    intro z hz hzv
    have h := card_shell_le_restricted_of_cw hC x z hz hzv (by omega) restrict short
    omega
  have exclusive := mixed_shell_le (u := s) (v := t) hC x (by omega) (by omega)
    (by omega) ((card_shell_le_cwRJ hC x s).trans outer)
  rw [filter_or]
  by_cases h : C.filter (fun y => hammingDist x y = t) = ∅
  · simpa [h] using bound s (Or.inl rfl)
  · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have empty : C.filter (fun y => hammingDist x y = s) = ∅ := by
      apply card_eq_zero.mp
      omega
    simpa [empty] using bound t (Or.inr rfl)

/-- A distance-22 neighbor reduces the distance-20 shell from thirteen to
seven. Neighbors at distances 24 and 26 share a single place and exclude
both inner shells. The modulo-four Walsh bound then rules out 990 words,
recovering the upper bound of Mounits, Etzion and Litsyn (2002). -/
public theorem upper_26_10 : UpperBound 26 10 989 := by
  apply upper_of_weighted_shells (n := 25) (e := 5) (a := 65260) (b := 245760)
    (u := 20) (v := 22) (cap := 13) (loss := 6) (fun w => w = 24 ∨ w = 26)
    [0,18890,9278,3014,878,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,878,3014,9278,18890,0]
  all_goals try decide
  intro C hC x
  apply two_outer_shell_allowance (small := 7) hC x (by decide) (by decide) (by decide)
    (by decide) (by decide) (cw_of_column_line 220 (-14) (by decide) (by decide))
    (cw_of_column_line 12 6 (by decide) (by decide)) (by decide)
  all_goals rw [← fastCW28_eq]; decide

/-- Partitioning a length-18 code on one coordinate gives two length-17
codes of size at most 37. This gives the bound tabulated by Best et al. -/
public theorem upper_18_8 : UpperBound 18 8 74 :=
  BinaryCodeShortening.upper_of_shortening upper_17_8

/-- Distances 20 and 22 share the outer place. A distance-18 neighbor
reduces the distance-16 shell from seven to four. The modulo-four Walsh
inequality rules out a 90-word code. -/
public theorem upper_22_10 : UpperBound 22 10 89 := by
  apply upper_of_weighted_shells (n := 21) (e := 5) (a := 1148) (b := 4608)
    (u := 16) (v := 18) (cap := 7) (loss := 3) (fun w => w = 20 ∨ w = 22)
    [0,238,110,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,110,238,0]
  all_goals try decide
  intro C hC x
  apply two_outer_shell_allowance (small := 4) hC x (by decide) (by decide) (by decide)
    (by decide) (by decide) (cw_of_column_line 60 (-6) (by decide) (by decide))
    (cw_of_column_line 4 4 (by decide) (by decide)) (by decide)
  all_goals rw [← fastCW28_eq]; decide

/-- Each distance-18 shell has at most thirteen words by counting column
weights. The shared Walsh weight of a 110-word subcode excludes that size. -/
public theorem upper_26_12 : UpperBound 26 12 109 := by
  apply upper_of_weighted_shells (n := 25) (e := 6) (a := 100) (b := 64)
    (u := 18) (v := 1) (cap := 13) (loss := 0) (fun _ => False)
    [0,20,6,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,6,20,0]
  all_goals try decide
  intro C hC x
  have cap : CWUpperBound 26 18 12 13 := cw_of_column_line 180 (-10) (by decide) (by decide)
  simpa using card_shell_of_cw hC x cap

/-- The farthest shell is incompatible with distance 16. The two outer
shells also share the allowance of the distance-18 shell. Adding those two
inequalities and the high-distance cap rules out a 62-word code. -/
public theorem upper_25_12 : UpperBound 25 12 61 := by
  classical
  intro D hD
  by_contra! h
  obtain ⟨E,hsize,hE,evenE⟩ := exists_evenDist_code_eq_card (n := 24) (e := 6) (by decide) hD
  obtain ⟨C,hsub,card⟩ := exists_subset_card_eq (show 62 ≤ E.card by omega)
  have hC : IsCode 12 C := fun x hx y hy => hE x (hsub hx) y (hsub hy)
  have evenC := fun x (hx : x ∈ C) y (hy : y ∈ C) => evenE x (hsub hx) y (hsub hy)
  let p : List ℕ := [0,157,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,157,0]
  let P := fastEvalKrawPoly 25 p
  let gain (w : ℕ) : ℤ := (if 2*(25-w) < 12 then 1600 else 0) +
    (if w = 16 then 224 else 0) + (if w = 24 then 5600 else 0) +
    (if w = 18 then 3072 else 0) + (if w = 20 then 6144 else 0) +
    (if w = 22 ∨ w = 24 then 15360 else 0)
  have row (x : Fin 25 → Fin 2) : ∑ y ∈ C, gain (hammingDist x y) ≤ 22560 := by
    have single := card_high_dist_le_one hC x
    have cap16 : CWUpperBound 25 16 12 25 := cw_of_column_line 544 (-14) (by decide) (by decide)
    have pair := mixed_shell_le (u := 16) (v := 24) hC x (by decide) (by decide) (by decide)
      (card_shell_of_cw hC x cap16)
    have band := two_outer_shell_allowance (u := 18) (v := 20) (s := 22) (t := 24)
      (cap := 5) (loss := 2) (small := 3) hC x (by decide) (by decide) (by decide)
      (by decide) (by decide) (cw_of_column_line 40 (-6) (by decide) (by decide))
      (cw_of_column_line 4 2 (by decide) (by decide)) (by decide)
      (by rw [← fastCW28_eq]; decide) (by rw [← fastCW28_eq]; decide)
    let N (w : ℕ) := (C.filter (fun y => hammingDist x y = w)).card
    let far := (C.filter (fun y => 2*(25-hammingDist x y) < 12)).card
    let outer := (C.filter (fun y => hammingDist x y = 22 ∨ hammingDist x y = 24)).card
    change far ≤ 1 at single
    change N 16 + 25*N 24 ≤ 25 at pair
    change N 18 + 2*N 20 + 5*outer ≤ 5 at band
    simp only [gain, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    exact_mod_cast (show far*1600 + N 16*224 + N 24*5600 + N 18*3072 +
      N 20*6144 + outer*15360 ≤ 22560 by omega)
  have total := sum_le_sum (s := C) (fun x _ => row x)
  have away : ∀ i : Fin 26, 12 ≤ i.val → i.val % 2 = 0 →
      1054 + (P i.val - gain i.val) ≤ 0 := by decide
  have high := radial_pair_upper (n := 24) (e := 6) 1054 (fun w => P w - gain w) C hC evenC away
  obtain ⟨w,low⟩ := BinaryCodeDelsarteModFour.polynomial_lower C (show C.card % 4 = 2 by omega) p
  simp_rw [← fastEvalKrawPoly_eq] at low
  change 2*(P 0 + P w.val) ≤ ∑ x ∈ C, ∑ y ∈ C, P (hammingDist x y) at low
  have cut : ∀ w : Fin 26, (62:ℤ)*(1054 + P 0 + 22560) <
      62*(62*1054) + 2*(P 0 + P w.val) := by decide
  have noGain : gain 0 = 0 := by decide
  simp only [sum_sub_distrib, card, noGain, sub_zero] at high
  simp only [sum_const, nsmul_eq_mul, card] at total
  norm_num only [Nat.cast_ofNat] at high total
  linarith only [high,total,low,cut w]

/-- The one-coordinate Johnson recurrence with an arbitrary certified
bound for the smaller constant-weight code. The coordinate deletion lemmas
come from the registry's proof of `cwUpperBound_cwRJ`. -/
public theorem cw_one_shortening {n w d b : ℕ} (small : CWUpperBound n w d b) :
    CWUpperBound (n+1) (w+1) d ((n+1)*b/(w+1)) := by
  classical
  intro C ⟨hw,hC⟩
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [← sum_column_ones C hw]
  have fiber (i : Fin (n+1)) : (C.filter (fun x => x i = 1)).card ≤ b := by
    let F := C.filter (fun x => x i = 1)
    have inj : Set.InjOn (removeCoord i) ↑F := by
      intro x hx y hy heq
      exact removeCoord_injOn_fiber i 1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 heq
    change F.card ≤ b
    rw [← card_image_of_injOn inj]
    apply small
    constructor
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨hxC,hxi⟩ := mem_filter.mp hx
      have h := bitWeight_eq_removeCoord_add i x
      rw [hw x hxC,hxi] at h
      simp at h
      omega
    · intro u hu v hv huv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      obtain ⟨hxC,hxi⟩ := mem_filter.mp hx
      obtain ⟨hyC,hyi⟩ := mem_filter.mp hy
      rw [← hammingDist_eq_removeCoord_of_eq i (hxi.trans hyi.symm)]
      exact hC x hxC y hyC (fun eq => huv (congrArg (removeCoord i) eq))
  simpa using sum_le_sum (s := (univ : Finset (Fin (n+1)))) (fun i _ => fiber i)

/-- Best et al.'s bound uses at most 142 words in the distance-eight shell.
Starting from seven words of weight five in length 17, three Johnson steps
give the shell cap. A degree-four Delsarte polynomial then excludes 280. -/
public theorem upper_20_8 : UpperBound 20 8 279 := by
  classical
  intro D hD
  by_contra! h
  obtain ⟨E,hsize,hE,evenE⟩ := exists_evenDist_code_eq_card (n := 19) (e := 4) (by decide) hD
  obtain ⟨C,hsub,card⟩ := exists_subset_card_eq (show 280 ≤ E.card by omega)
  have hc : IsCode 8 C := fun x hx y hy => hE x (hsub hx) y (hsub hy)
  have evenC := fun x (hx : x ∈ C) y (hy : y ∈ C) => evenE x (hsub hx) y (hsub hy)
  have base : CWUpperBound 17 5 8 7 := cw_of_column_line 12 6 (by decide) (by decide)
  have next : CWUpperBound 18 6 8 21 := cw_one_shortening base
  have third : CWUpperBound 19 7 8 57 := cw_one_shortening next
  have cap : CWUpperBound 20 8 8 142 := cw_one_shortening third
  let p : List ℕ := [0,104,32,8,1]
  let P := fastEvalKrawPoly 20 p
  have upper := BinaryCodeDelsarteModFour.radial_pair_upper_with_cap (n := 19) (e := 4)
    275 384 142 (fun w => decide (w = 8)) P C hc evenC
    (fun x _ => by simpa using card_shell_of_cw hc x cap) (by decide)
  have lower := polynomial_nonneg C p
  simp_rw [← fastEvalKrawPoly_eq] at lower
  change 0 ≤ ∑ x ∈ C, ∑ y ∈ C, P (hammingDist x y) at lower
  have diag : P 0 = 22125 := by decide
  rw [card,diag] at upper
  norm_num at upper
  linarith only [upper,lower]

end LeapsInBounds.Proofs.BinaryCodeConstantWeightPlotkin
