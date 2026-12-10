module

public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! # Boolean truth tables packed into natural numbers

The r-th bit of plane k i records bit i of row r of the k-variable
truth table. Intersecting and complementing entire columns therefore
checks a Boolean constraint on every assignment at once. -/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineGeneralSeven

def plane : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i =>
    if i=k then (2^(2^k)-1) <<< (2^k)
    else let v := plane k i; v ||| (v <<< (2^k))

theorem plane_read (k i r : Nat) :
    (plane k i).testBit r = (decide (r<2^k) && r.testBit i) := by
  induction k generalizing r with
  | zero =>
    by_cases h : r=0 <;> simp [plane,h]
  | succ k ih =>
    by_cases hi : i=k
    · subst i
      simp only [plane,if_pos rfl,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      by_cases hl : r < 2^k
      · simp [Nat.not_le_of_lt hl,Nat.testBit_lt_two_pow hl]
      · have ge : 2^k ≤ r := by omega
        by_cases hr : r<2^(k+1)
        · have bit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge hr
          have low : r-2^k < 2^k := by rw [pow_succ] at hr; omega
          simp [ge,hr,bit,low]
        · have large : ¬r-2^k < 2^k := by rw [pow_succ] at hr; omega
          simp [hr,large]
    · simp only [plane,if_neg hi,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
      by_cases hl : r < 2^k
      · have hr : r<2^(k+1) := by rw [pow_succ]; omega
        simp [hl,hr,Nat.not_le_of_lt hl]
      · have ge : 2^k ≤ r := by omega
        by_cases hr : r<2^(k+1)
        · have low : r-2^k < 2^k := by rw [pow_succ] at hr; omega
          have same : (r-2^k).testBit i = r.testBit i := by
            rcases lt_or_gt_of_ne hi with small|large
            · simpa only [Nat.add_sub_of_le ge] using (Nat.testBit_two_pow_add_gt small (r-2^k)).symm
            · have bound : 2^(k+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) large
              rw [Nat.testBit_lt_two_pow (hr.trans_le bound),
                Nat.testBit_lt_two_pow (lt_of_le_of_lt (Nat.sub_le _ _) (hr.trans_le bound))]
          simp [hl,hr,ge,low,same]
        · have large : ¬r-2^k < 2^k := by rw [pow_succ] at hr; omega
          simp [hl,hr,large]

end LeapsInBounds.Proofs.AffineGeneralSeven
