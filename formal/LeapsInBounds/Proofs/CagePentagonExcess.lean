module

public import LeapsInBounds.Proofs.CageMooreDiameter
public import LeapsInBounds.Proofs.CageRobertson
public import LeapsInBounds.Proofs.DegreeDiameterSmallDefect
import Mathlib.Tactic

/-!
# Excluding one vertex beyond the Moore order

At the Moore order a girth-five graph has diameter two. With one
additional vertex its pentagon count must satisfy a congruence modulo
five. The two obstructions can be supplied independently.
-/

namespace LeapsInBounds.Proofs.CagePentagonExcess

open SimpleGraph Finset

/-- Write the degree as `a+1`. A strict diameter-two bound excludes the
Moore order. Failure of the congruence at excess one excludes the next order. -/
public theorem lower_of_residue {a u : ℕ}
    (upper : DegreeDiameter.UpperBound (a+1) 2 u) (strict : u < (a+1)^2 + 1)
    (residue : let v : ZMod 5 := (a+1)^2 + 2
               v * (a+1) * a^2 ≠ v * (a+1)) :
    Cage.LowerBound (a+1) 5 ((a+1)^2 + 3) := by
  have moore : (a+1)^2 + 1 = 1 + (a+1) * ∑ j ∈ range 2, ((a+1)-1)^j := by
    simp [Finset.sum_range_succ, pow_two] <;> ring
  have bound := CageMooreDiameter.lower_of_diameter moore upper strict
  intro n hn G hG
  classical
  by_cases small : n < (a+1)^2 + 1 + 1
  · exact bound n small G hG
  have ord : n = (a+1)^2 + 2 := by omega
  have reg (v : Fin n) : G.degree v = a+1 := by
    rw [← hG.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have congr := CageRobertson.pentagon_congruence G reg hG.2 (e := 1) (by omega) (by decide)
  rw [ord] at congr
  push_cast at congr
  exact residue (by simpa using congr)

public theorem lower_8_5 : Cage.LowerBound 8 5 67 :=
  lower_of_residue (a := 7) DegreeDiameterSmallDefect.upper_eight (by decide) (by decide)

end LeapsInBounds.Proofs.CagePentagonExcess
