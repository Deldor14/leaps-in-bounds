module

public import LeapsInBounds.Proofs.CageMooreDiameter
public import LeapsInBounds.Proofs.DegreeDiameterDamerell
import Mathlib.Tactic

/-!
# An odd-degree cage cannot have one vertex more than the Moore order

For positive radius the Moore order is even in odd degree. Every regular
graph of odd degree has even order, so excluding the Moore order also
excludes one more vertex.
-/

namespace LeapsInBounds.Proofs.CageOddMoore

open Finset

private theorem next_order_odd {d k m : ℕ} (degree : Odd d) (radius : 0 < k)
    (moore : m = 1 + d * ∑ j ∈ range k, (d-1)^j) : Odd (m+1) := by
  obtain ⟨b, hb⟩ := degree
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero radius.ne'
  subst d
  simp only [Finset.sum_range_succ', pow_zero, pow_succ, ← Finset.sum_mul] at moore
  have one : 2*b+1-1 = 2*b := by omega
  rw [one] at moore
  refine ⟨1+b+(2*b+1)*b*(∑ j ∈ range l, (2*b)^j), ?_⟩
  rw [moore]
  ring

/-- A strict degree-diameter bound excludes two successive cage orders
when the degree is odd. The statement works for every positive radius. -/
public theorem lower_of_diameter {d k m u : ℕ} (degree : Odd d) (radius : 0 < k)
    (moore : m = 1 + d * ∑ j ∈ range k, (d-1)^j)
    (upper : DegreeDiameter.UpperBound d k u) (strict : u < m) :
    Cage.LowerBound d (2*k+1) (m+2) :=
  CageMooreDiameter.round_odd degree (next_order_odd degree radius moore)
    (CageMooreDiameter.lower_of_diameter moore upper strict)

/-- The Moore order is 302 and N(7,3) is at most 300. -/
public theorem lower_7_7 : Cage.LowerBound 7 7 304 :=
  lower_of_diameter (k := 3) (m := 302) (by decide) (by decide) (by decide)
    DegreeDiameterDamerell.upper_7_3 (by decide)

end LeapsInBounds.Proofs.CageOddMoore
