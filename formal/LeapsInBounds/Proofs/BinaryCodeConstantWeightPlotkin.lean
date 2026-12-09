module

public import LeapsInBounds.Proofs.BinaryCodeRestrictedShell
import Mathlib.Tactic

/-! A constant-weight Plotkin bound counts the ones in all columns.
An affine upper bound for the contribution of a column can be summed
because the total number of ones is fixed by the common word weight. -/

namespace LeapsInBounds.Proofs.BinaryCodeConstantWeightPlotkin

open Finset BinaryCode BinaryCodeDelsarteMixedShell BinaryCodeRestrictedShell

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
    calc
      _ = ∑ i : Fin n, ∑ x ∈ C, (x i).val := by
        apply sum_congr rfl
        intro i _
        dsimp only [one]
        rw [card_eq_sum_ones, sum_filter]
        apply sum_congr rfl
        intro x _
        rcases fin2_eq_zero_or_one (x i) with hx | hx <;> simp [hx]
      _ = ∑ x ∈ C, bitWeight x := sum_comm
      _ = _ := by
        rw [sum_congr rfl (fun x hx => hE.1 x (hsub hx)), sum_const, nsmul_eq_mul, card]
        simp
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

end LeapsInBounds.Proofs.BinaryCodeConstantWeightPlotkin
