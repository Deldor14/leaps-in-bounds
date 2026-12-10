module

public import LeapsInBounds.Proofs.RectilinearCrossingABFLS

/-!
# ABFLS (2007) lower bound instances for rectilinear crossing numbers

Specializes `RectilinearCrossingABFLS.lower_abfls` (Theorem 2 of Ábrego, Balogh,
Fernández-Merchant, Leaños & Salazar, 2007) to `n = 7 .. 100`.
-/

namespace LeapsInBounds.Proofs.RectilinearCrossingABFLSInstances

open Finset RectilinearCrossing
open LeapsInBounds.Proofs.RectilinearCrossingABFLS

private def choose2 (n : ℕ) : ℕ := n * (n - 1) / 2
private def choose4 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) * (n - 3) / 24

private def abflsAcc (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, se, acc =>
    let se' := se + (3 * k + 3 - n)
    let e := 3 * choose2 (k + 2) + se'
    abflsAcc n steps (k + 1) se' (acc + (n - 2 * k - 3) * e)

private def abflsLin (n : ℕ) : ℕ :=
  let m := (n - 2) / 2
  3 * choose4 n + abflsAcc n m 0 0 0 - m * (n - 2 - m) * choose2 n

private theorem choose2_eq (n : ℕ) : n.choose 2 = choose2 n := by
  rw [Nat.choose_two_right]; rfl

private theorem choose4_eq (n : ℕ) : n.choose 4 = choose4 n := by
  have h1 : n.choose 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
    have := Nat.descFactorial_eq_factorial_mul_choose n 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero, mul_one] at this
    have h24 : Nat.succ 3 * (Nat.succ 2 * (Nat.succ 1 * (Nat.succ 0 * 1))) = 24 := rfl
    rw [h24] at this
    calc n.choose 4 * 24 = 24 * n.choose 4 := by ring
      _ = (n - 3) * ((n - 2) * ((n - 1) * n)) := this.symm
      _ = n * (n - 1) * (n - 2) * (n - 3) := by ring
  unfold choose4
  rw [← h1, Nat.mul_div_cancel _ (by decide)]

private theorem abflsAcc_eq (n steps k se acc : ℕ)
    (hse : se = ∑ j ∈ range k, (3 * j + 3 - n)) :
    abflsAcc n steps k se acc =
      acc + ∑ i ∈ range steps, (n - 2 * (k + i) - 3) * E_thm2 n (k + i) := by
  induction steps generalizing k se acc with
  | zero => simp [abflsAcc]
  | succ steps ih =>
    simp only [abflsAcc]
    have hse' : se + (3 * k + 3 - n) = ∑ j ∈ range (k + 1), (3 * j + 3 - n) := by
      rw [Finset.sum_range_succ, hse]
    rw [ih (k + 1) _ _ hse', Finset.sum_range_succ']
    have he : 3 * choose2 (k + 2) + (se + (3 * k + 3 - n)) = E_thm2 n k := by
      unfold E_thm2; rw [choose2_eq, hse']
    rw [he]
    have hshift : ∑ i ∈ range steps, (n - 2 * (k + 1 + i) - 3) * E_thm2 n (k + 1 + i) =
        ∑ i ∈ range steps, (n - 2 * (k + (i + 1)) - 3) * E_thm2 n (k + (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : k + 1 + i = k + (i + 1) := by omega
      rw [this]
    rw [hshift, Nat.add_zero]; omega

private theorem abflsBound_eq_lin (n : ℕ) (hn : 5 ≤ n) : abflsBound n = abflsLin n := by
  unfold abflsBound abflsLin
  have hnot : ¬ n < 5 := by omega
  simp only [hnot, ↓reduceIte]
  rw [choose4_eq, choose2_eq, abflsAcc_eq n ((n - 2) / 2) 0 0 0 (by simp)]
  simp only [Nat.zero_add]

private theorem lower_abfls_lin (n : ℕ) (hn : 5 ≤ n := by decide) : LowerBound n (abflsLin n) := by
  rw [← abflsBound_eq_lin n hn]
  exact lower_abfls n

private theorem lower_abfls_eq (n v : ℕ) (hn : 5 ≤ n := by decide) (hv : abflsLin n = v := by rfl) :
    LowerBound n v :=
  hv ▸ lower_abfls_lin n hn


public theorem lower_7 : LowerBound 7 9 := lower_abfls_eq 7 9
public theorem lower_8 : LowerBound 8 19 := lower_abfls_eq 8 19
public theorem lower_9 : LowerBound 9 36 := lower_abfls_eq 9 36
public theorem lower_10 : LowerBound 10 62 := lower_abfls_eq 10 62
public theorem lower_11 : LowerBound 11 102 := lower_abfls_eq 11 102
public theorem lower_12 : LowerBound 12 153 := lower_abfls_eq 12 153
public theorem lower_13 : LowerBound 13 229 := lower_abfls_eq 13 229
public theorem lower_14 : LowerBound 14 323 := lower_abfls_eq 14 323
public theorem lower_15 : LowerBound 15 447 := lower_abfls_eq 15 447
public theorem lower_16 : LowerBound 16 601 := lower_abfls_eq 16 601
public theorem lower_17 : LowerBound 17 798 := lower_abfls_eq 17 798
public theorem lower_18 : LowerBound 18 1026 := lower_abfls_eq 18 1026
public theorem lower_19 : LowerBound 19 1318 := lower_abfls_eq 19 1318
public theorem lower_20 : LowerBound 20 1652 := lower_abfls_eq 20 1652
public theorem lower_21 : LowerBound 21 2055 := lower_abfls_eq 21 2055
public theorem lower_22 : LowerBound 22 2521 := lower_abfls_eq 22 2521
public theorem lower_23 : LowerBound 23 3075 := lower_abfls_eq 23 3075
public theorem lower_24 : LowerBound 24 3690 := lower_abfls_eq 24 3690
public theorem lower_25 : LowerBound 25 4426 := lower_abfls_eq 25 4426
public theorem lower_26 : LowerBound 26 5238 := lower_abfls_eq 26 5238
public theorem lower_27 : LowerBound 27 6174 := lower_abfls_eq 27 6174
public theorem lower_28 : LowerBound 28 7218 := lower_abfls_eq 28 7218
public theorem lower_29 : LowerBound 29 8411 := lower_abfls_eq 29 8411
public theorem lower_30 : LowerBound 30 9705 := lower_abfls_eq 30 9705
public theorem lower_31 : LowerBound 31 11195 := lower_abfls_eq 31 11195
public theorem lower_32 : LowerBound 32 12805 := lower_abfls_eq 32 12805
public theorem lower_33 : LowerBound 33 14610 := lower_abfls_eq 33 14610
public theorem lower_34 : LowerBound 34 16580 := lower_abfls_eq 34 16580
public theorem lower_35 : LowerBound 35 18776 := lower_abfls_eq 35 18776
public theorem lower_36 : LowerBound 36 21123 := lower_abfls_eq 36 21123
public theorem lower_37 : LowerBound 37 23759 := lower_abfls_eq 37 23759
public theorem lower_38 : LowerBound 38 26569 := lower_abfls_eq 38 26569
public theorem lower_39 : LowerBound 39 29661 := lower_abfls_eq 39 29661
public theorem lower_40 : LowerBound 40 32987 := lower_abfls_eq 40 32987
public theorem lower_41 : LowerBound 41 36632 := lower_abfls_eq 41 36632
public theorem lower_42 : LowerBound 42 40488 := lower_abfls_eq 42 40488
public theorem lower_43 : LowerBound 43 44744 := lower_abfls_eq 43 44744
public theorem lower_44 : LowerBound 44 49238 := lower_abfls_eq 44 49238
public theorem lower_45 : LowerBound 45 54117 := lower_abfls_eq 45 54117
public theorem lower_46 : LowerBound 46 59311 := lower_abfls_eq 46 59311
public theorem lower_47 : LowerBound 47 64933 := lower_abfls_eq 47 64933
public theorem lower_48 : LowerBound 48 70836 := lower_abfls_eq 48 70836
public theorem lower_49 : LowerBound 49 77268 := lower_abfls_eq 49 77268
public theorem lower_50 : LowerBound 50 84012 := lower_abfls_eq 50 84012
public theorem lower_51 : LowerBound 51 91260 := lower_abfls_eq 51 91260
public theorem lower_52 : LowerBound 52 98916 := lower_abfls_eq 52 98916
public theorem lower_53 : LowerBound 53 107125 := lower_abfls_eq 53 107125
public theorem lower_54 : LowerBound 54 115695 := lower_abfls_eq 54 115695
public theorem lower_55 : LowerBound 55 124941 := lower_abfls_eq 55 124941
public theorem lower_56 : LowerBound 56 134583 := lower_abfls_eq 56 134583
public theorem lower_57 : LowerBound 57 144864 := lower_abfls_eq 57 144864
public theorem lower_58 : LowerBound 58 155658 := lower_abfls_eq 58 155658
public theorem lower_59 : LowerBound 59 167146 := lower_abfls_eq 59 167146
public theorem lower_60 : LowerBound 60 179085 := lower_abfls_eq 60 179085
public theorem lower_61 : LowerBound 61 191865 := lower_abfls_eq 61 191865
public theorem lower_62 : LowerBound 62 205135 := lower_abfls_eq 62 205135
public theorem lower_63 : LowerBound 63 219195 := lower_abfls_eq 63 219195
public theorem lower_64 : LowerBound 64 233885 := lower_abfls_eq 64 233885
public theorem lower_65 : LowerBound 65 249426 := lower_abfls_eq 65 249426
public theorem lower_66 : LowerBound 66 265518 := lower_abfls_eq 66 265518
public theorem lower_67 : LowerBound 67 282634 := lower_abfls_eq 67 282634
public theorem lower_68 : LowerBound 68 300344 := lower_abfls_eq 68 300344
public theorem lower_69 : LowerBound 69 319011 := lower_abfls_eq 69 319011
public theorem lower_70 : LowerBound 70 338437 := lower_abfls_eq 70 338437
public theorem lower_71 : LowerBound 71 358887 := lower_abfls_eq 71 358887
public theorem lower_72 : LowerBound 72 379998 := lower_abfls_eq 72 379998
public theorem lower_73 : LowerBound 73 402334 := lower_abfls_eq 73 402334
public theorem lower_74 : LowerBound 74 425378 := lower_abfls_eq 74 425378
public theorem lower_75 : LowerBound 75 449562 := lower_abfls_eq 75 449562
public theorem lower_76 : LowerBound 76 474646 := lower_abfls_eq 76 474646
public theorem lower_77 : LowerBound 77 500943 := lower_abfls_eq 77 500943
public theorem lower_78 : LowerBound 78 528021 := lower_abfls_eq 78 528021
public theorem lower_79 : LowerBound 79 556543 := lower_abfls_eq 79 556543
public theorem lower_80 : LowerBound 80 585897 := lower_abfls_eq 80 585897
public theorem lower_81 : LowerBound 81 616590 := lower_abfls_eq 81 616590
public theorem lower_82 : LowerBound 82 648336 := lower_abfls_eq 82 648336
public theorem lower_83 : LowerBound 83 681500 := lower_abfls_eq 83 681500
public theorem lower_84 : LowerBound 84 715575 := lower_abfls_eq 84 715575
public theorem lower_85 : LowerBound 85 751331 := lower_abfls_eq 85 751331
public theorem lower_86 : LowerBound 86 788053 := lower_abfls_eq 86 788053
public theorem lower_87 : LowerBound 87 826329 := lower_abfls_eq 87 826329
public theorem lower_88 : LowerBound 88 865823 := lower_abfls_eq 88 865823
public theorem lower_89 : LowerBound 89 906956 := lower_abfls_eq 89 906956
public theorem lower_90 : LowerBound 90 949140 := lower_abfls_eq 90 949140
public theorem lower_91 : LowerBound 91 993260 := lower_abfls_eq 91 993260
public theorem lower_92 : LowerBound 92 1038490 := lower_abfls_eq 92 1038490
public theorem lower_93 : LowerBound 93 1085505 := lower_abfls_eq 93 1085505
public theorem lower_94 : LowerBound 94 1133915 := lower_abfls_eq 94 1133915
public theorem lower_95 : LowerBound 95 1184201 := lower_abfls_eq 95 1184201
public theorem lower_96 : LowerBound 96 1235688 := lower_abfls_eq 96 1235688
public theorem lower_97 : LowerBound 97 1289384 := lower_abfls_eq 97 1289384
public theorem lower_98 : LowerBound 98 1344344 := lower_abfls_eq 98 1344344
public theorem lower_99 : LowerBound 99 1401336 := lower_abfls_eq 99 1401336
public theorem lower_100 : LowerBound 100 1459912 := lower_abfls_eq 100 1459912

end LeapsInBounds.Proofs.RectilinearCrossingABFLSInstances
