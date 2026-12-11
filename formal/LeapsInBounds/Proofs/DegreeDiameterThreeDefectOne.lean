module

public import LeapsInBounds.Proofs.DegreeDiameterThreeTrace
import Mathlib.Tactic

/-!
# Diameter three in degrees congruent to four modulo five

For these degrees the walk polynomial has the same reduction modulo five.
A single identity for its first three Frobenius powers excludes defect one.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterThreeDefectOne

open Polynomial DegreeDiameterThreeTrace

private noncomputable def F : (ZMod 5)[X] := X^3 + X^2 - 6*X - 3

/-- Modulo the annihilator, the first three Frobenius powers have a
particularly simple sum. The quotient is included to make the check small. -/
private lemma polynomial_identity :
    X^25 + X^5 + X + 1 - (F^2 - 1) =
      (1 + 2*X + 2*X^2 + 2*X^3 + 2*X^4 + 4*X^5 + 2*X^7 + 4*X^8 + X^9 + 2*X^10 + 4*X^11 + 2*X^13 + 4*X^14 + 3*X^15 + 3*X^16 + 2*X^17 + X^18) *
        ((X - 4) * (F^2 - 1)) := by
  have : CharP (ZMod 5)[X] 5 := inferInstance
  unfold F
  ring_nf
  reduce_mod_char!
  ring_nf
  reduce_mod_char!

/-- The same polynomial certificate applies in every degree `5a+4`. -/
public theorem upper_class (a : ℕ) :
    let r := 5*a+3
    DegreeDiameter.UpperBound (r+1) 3 ((r+1)*(r^2+r+1)-1) := by
  let r := 5*a+3
  have five : (5 : ZMod 5) = 0 := by decide
  have hr : (r : ZMod 5) = 3 := by simp [r,Nat.cast_add,Nat.cast_mul,five]
  have hr' : (r : (ZMod 5)[X]) = 3 := by
    simpa only [map_natCast,map_ofNat] using congrArg (C : ZMod 5 →+* (ZMod 5)[X]) hr
  have hf : walkPoly (ZMod 5) r = F := by
    simp only [walkPoly,F,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,hr',mul_one]
    ring
  apply upper_of_trace (r := r) (p := 5) (by dsimp [r]; omega) (by decide) 1
  · rw [hf]
    simp only [nsmul_eq_mul,Nat.cast_add,hr',Nat.cast_one,mul_one]
    obtain ⟨q,hq⟩ : ∃ q, X^25 + X^5 + X + 1 - (F^2 - 1) = q * ((X-4)*(F^2-1)) :=
      ⟨_,polynomial_identity⟩
    refine ⟨q,?_⟩
    convert hq using 1 <;> ring
  · dsimp only
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_one,Nat.cast_ofNat,hr]
    decide

public theorem upper : DegreeDiameter.UpperBound 4 3 51 := upper_class 0

public theorem upper_fourteen : DegreeDiameter.UpperBound 14 3 2561 := upper_class 2

end LeapsInBounds.Proofs.DegreeDiameterThreeDefectOne
