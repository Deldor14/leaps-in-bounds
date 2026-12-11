module

public import LeapsInBounds.Proofs.CageSevenExcess
import all LeapsInBounds.Proofs.CageSevenExcess
import all LeapsInBounds.Proofs.DegreeDiameterThreeAllDegrees
import LeapsInBounds.Proofs.DegreeDiameterThreeLargeDegree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Girth seven with excess one in every degree

A regular graph of girth seven and degree at least three has at least
two vertices more than the Moore bound. The annihilating polynomial
is shared with diameter three, while the order and trace residue change.
-/

namespace LeapsInBounds.Proofs.CageSevenAllDegrees

open Matrix SimpleGraph Finset Polynomial DegreeDiameterThreeTrace
open DegreeDiameterThreeAllDegrees (den lhs dense jumps)

private theorem test {r p : ℕ} (hr : 2 ≤ r) (prime : Nat.Prime p) (a b c j : ℕ)
    (terms : List (ℕ × ℕ)) (divides : den p r ∣ lhs p r a b c j terms)
    (residue : let k : ℕ := (r+1)*(r^2+r+1)
      let n := k+2
      a • (n : ZMod p) + c • ((n*(r+1) : ℕ) : ZMod p) + j • (k • (n : ZMod p)) ≠ 0) :
    Cage.LowerBound (r+1) 7 ((r+1)*(r^2+r+1)+3) := by
  apply CageSevenExcess.lower_of_no_regular hr
  intro n _ G _ order reg girth
  apply DegreeDiameterThreeAllDegrees.trace_test prime a b c j terms divides G reg
    (CageSevenExcess.equations G (ZMod p) reg girth order)
  exact order ▸ residue

private lemma small_4 : Cage.LowerBound 4 7 55 := by
  apply test (r := 3) (p := 5) (by decide) (by decide) 1 3 0 4 [(2,1),(1,5)]
  · refine ⟨dense 5 [1,2,2,2,2,4,0,2] +
        X^8 * dense 5 [4,1,2,4,0,2,4,3] +
        X^16 * dense 5 [3,2,1],?_⟩
    have : CharP (ZMod 5)[X] 5 := inferInstance
    simp only [lhs,den,jumps,walkPoly,dense,nsmul_eq_mul]
    norm_num1
    ring_nf
    reduce_mod_char!
    ring_nf
  · dsimp only
    simp only [nsmul_eq_mul]
    decide

private lemma small_8 : Cage.LowerBound 8 7 459 := by
  apply test (r := 7) (p := 5) (by decide) (by decide) 0 2 3 4 [(4,1),(1,4)]
  · exact DegreeDiameterThreeAllDegrees.certificate_8
  · dsimp only
    simp only [nsmul_eq_mul]
    decide

private lemma small_10 : Cage.LowerBound 10 7 913 := by
  apply test (r := 9) (p := 23) (by decide) (by decide) 21 8 1 11 [(21,1),(22,2),(1,4)]
  · refine ⟨dense 23 [10,6,20,18,0,1,1,10] +
        X^8 * dense 23 [13,11,3,21,11,0,4,19] +
        X^16 * dense 23 [16,22,16,20,13,15,5,4] +
        X^24 * dense 23 [8,20,7,8,4,3,5,5] +
        X^32 * dense 23 [12,0,2,4,12,10,16,1] +
        X^40 * dense 23 [17,11,22,10,5,14,2,15] +
        X^48 * dense 23 [21,6,8,13,8,2,6,0] +
        X^56 * dense 23 [13,9,8,15,10,0,18,4] +
        X^64 * dense 23 [20,20,0,12,16,22,19,12] +
        X^72 * dense 23 [21,19,15,21,22,0,22,17] +
        X^80 * dense 23 [10,1,15,4,8,1],?_⟩
    have : CharP (ZMod 23)[X] 23 := inferInstance
    simp only [lhs,den,jumps,walkPoly,dense,nsmul_eq_mul]
    norm_num1
    ring_nf
    reduce_mod_char!
    ring_nf
    reduce_mod_char!
  · dsimp only
    simp only [nsmul_eq_mul]
    decide

private lemma small_12 : Cage.LowerBound 12 7 1599 := by
  apply test (r := 11) (p := 13) (by decide) (by decide) 12 6 8 4 [(4,1),(1,4)]
  · refine ⟨dense 13 [8,6,8,3,2,1,9,11] +
        X^8 * dense 13 [2,8,7,4,6,6,6,2] +
        X^16 * dense 13 [6,3,7,11,4,7,1,2] +
        X^24 * dense 13 [2,10,7,5,0,11,1,7] +
        X^32 * dense 13 [10,9,7,11,1,5,9,0] +
        X^40 * dense 13 [11,12,5,11,10,1],?_⟩
    have : CharP (ZMod 13)[X] 13 := inferInstance
    simp only [lhs,den,jumps,walkPoly,dense,nsmul_eq_mul]
    norm_num1
    ring_nf
    reduce_mod_char!
    ring_nf
    reduce_mod_char!
  · dsimp only
    simp only [nsmul_eq_mul]
    decide

private lemma large {r : ℕ} (hr : 12 ≤ r) :
    Cage.LowerBound (r+1) 7 ((r+1)*(r^2+r+1)+3) := by
  apply CageSevenExcess.lower_of_no_regular (by omega)
  intro n _ G _ order reg girth
  obtain ⟨a,ha⟩ := DegreeDiameterThreeLargeDegree.order_multiple hr G
    (fun R _ => (CageSevenExcess.equations G R reg girth order).2)
  rw [order] at ha
  have eq : ((r:ℤ)+1)*((r:ℤ)^2+r+1)+2 = (a:ℤ)*(3*((r:ℤ)+1)+1) := by exact_mod_cast ha
  let d : ℤ := r+1
  have dvd : 3*d+1 ∣ 41 := ⟨27*a-(9*d^2-12*d+13),by
    dsimp [d]; linear_combination 27 * eq⟩
  have le := Int.le_of_dvd (by decide : (0:ℤ)<41) dvd
  dsimp [d] at dvd le
  have : r = 12 := by omega
  subst r
  exact (by decide : ¬ (3*((12:ℤ)+1)+1 ∣ 41)) dvd

/-- The girth-seven case of the Bannai–Ito excess-one theorem. -/
public theorem lower {r : ℕ} (hr : 2 ≤ r) :
    Cage.LowerBound (r+1) 7 ((r+1)*(r^2+r+1)+3) := by
  by_cases high : 12 ≤ r
  · exact large high
  by_cases even : r % 2 = 0
  · apply CageSevenExcess.lower_of_no_regular hr
    intro n _ G _ order reg girth
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [reg,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
    have reduced := congrArg (· % 2) hs
    simp [order,Nat.mul_mod,Nat.add_mod,Nat.pow_mod,even] at reduced
  have cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by omega
  rcases cases with h | h | h | h | h <;> subst r
  · exact small_4
  · exact CageSevenExcess.lower_six
  · exact small_8
  · exact small_10
  · exact small_12

public theorem lower_eight : Cage.LowerBound 8 7 459 := lower (r := 7) (by decide)

end LeapsInBounds.Proofs.CageSevenAllDegrees
