module

public import LeapsInBounds.Proofs.CageEvenTwo
public import LeapsInBounds.Proofs.CageRegularPentagon
import LeapsInBounds.Proofs.CageMooreDiameter
import Mathlib.Tactic

/-! Lower bounds at girth ten from the ordinary and antipodal trace recurrences. -/

namespace LeapsInBounds.Proofs.CageEvenTwoTrace

open SimpleGraph Finset

/-- Combine the obstructions at Moore equality and excess one with a supplied
excess-two obstruction. -/
public theorem lower_of_excess_two {q : ℕ} (hq : 3 ≤ q)
    (two_impossible : ∀ {n : ℕ}, n = 2*(1+q*∑ j ∈ range 4, q^j)+2 →
      ∀ G : SimpleGraph (Fin n), Cage.IsRegularOfGirth G (q+1) 10 → False) :
    Cage.LowerBound (q+1) 10 (2*(1+q*∑ j ∈ range 4, q^j)+3) := by
  intro n hn G spec
  classical
  let m := 2*(1+q*∑ j ∈ range 4, q^j)
  change n < m+3 at hn
  by_cases small : n < m
  · have h := MooreBound.even (q+1) 5 (by omega)
    simp only [Nat.add_sub_cancel] at h
    exact h n small G spec
  by_cases zero : n = m
  · apply CageRegularPentagon.no_moore (d := q+1) (by omega) _ G spec
    simpa [m] using zero
  by_cases one : n = m+1
  · apply CageEvenExcess.no_excess_one (d := q+1) (r := 5) (by omega) (by decide) _ G spec
    simpa [m] using one
  have two : n = m+2 := by omega
  exact two_impossible two G spec

/-- At girth ten the Moore bound improves by three in these degree classes. -/
public theorem lower {q : ℕ} (hq : 3 ≤ q) (residue : q%7 = 3 ∨ q%7 = 4 ∨ q%7 = 5) :
    Cage.LowerBound (q+1) 10 (2*(1+q*∑ j ∈ range 4, q^j)+3) := by
  apply lower_of_excess_two hq
  intro n two G spec
  classical
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  apply CageEvenTwo.no_excess_two G hq residue _ spec.2 two
  intro v
  rw [←spec.1 v,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]

/-- At degree five, order 684 is impossible by the trace obstruction,
and order 685 is impossible by the handshake lemma. -/
public theorem lower_five_ten : Cage.LowerBound 5 10 686 := by
  apply CageMooreDiameter.round_odd (by decide : Odd 5) (by decide : Odd 685)
  exact lower (q := 4) (by decide) (by decide)

end LeapsInBounds.Proofs.CageEvenTwoTrace
