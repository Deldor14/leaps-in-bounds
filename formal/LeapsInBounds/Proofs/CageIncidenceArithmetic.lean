module

public import LeapsInBounds.Proofs.CageBiplane
public import LeapsInBounds.Proofs.MooreBound
import Mathlib.Tactic

/-!
# An arithmetic improvement of the Moore bound in girth six

At both the Moore order and Moore order plus two, the incidence matrix
forces the same sum-of-two-squares condition when `4 ∣ q*(q+1)+2`.
Bipartiteness at small excess also excludes the two intervening odd orders.
-/

namespace LeapsInBounds.Proofs.CageIncidenceArithmetic

open Finset SimpleGraph

/-- A Bruck–Ryser obstruction together with the determinant of the
missing matching excludes the first four possible orders. -/
public theorem lower {q : ℕ} (hq : 4 ≤ q) (div4 : 4 ∣ q*(q+1)+2)
    (obstruction : ¬ ∃ a b : ℕ, q=a^2+b^2) :
    Cage.LowerBound (q+1) 6 (2*(q*(q+1)+1)+4) := by
  intro n hn G spec
  let v := q*(q+1)+1
  have moore : 2*(1+(q+1-1)*∑ j ∈ range (3-1), (q+1-1)^j) = 2*v := by
    simp [v,sum_range_succ]
    ring
  have hmin : 2*v ≤ n := by
    by_contra! h
    exact MooreBound.even (q+1) 3 (by omega) n (by rwa [moore]) G spec
  let e := n-2*v
  have limit : e+2 ≤ q+1 := by dsimp [e,v] at *; omega
  have ord : n = 2*(1+(q+1-1)*∑ j ∈ range (3-1), (q+1-1)^j)+e := by
    rw [moore]; dsimp [e]; omega
  obtain ⟨bip,m,half⟩ := CageSmallExcessBipartite.bipartite_and_even (r := 3)
    (d := q+1) (e := e) (by decide) limit ord G spec
  apply obstruction
  apply CageBiplane.incidence_necessary (by omega) div4 _ half G spec bip
  dsimp [v] at hmin
  omega

/-- The projective-plane parameter is 14 in degree 15. -/
public theorem lower_fifteen_six : Cage.LowerBound 15 6 426 := by
  apply lower (q := 14) (by decide) (by decide)
  rintro ⟨a,b,eq⟩
  have ha : a≤3 := by nlinarith
  have hb : b≤3 := by nlinarith
  interval_cases a <;> interval_cases b <;> contradiction

end LeapsInBounds.Proofs.CageIncidenceArithmetic
