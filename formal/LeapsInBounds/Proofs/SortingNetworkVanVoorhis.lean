module

public import LeapsInBounds.Statements.SortingNetwork
public import LeapsInBounds.Proofs.SortingNetworkSearch.Sorting.Defs
import LeapsInBounds.Proofs.SortingNetworkSearch.Answers.lower_iff
import LeapsInBounds.Proofs.SortingNetworkSearch.Answers.vv
import LeapsInBounds.Proofs.SortingNetworkSearch.Size8

/-!
# Transporting lower bounds between widths

Van Voorhis's one-value bound follows the largest input. The integrated
proof of Reticuli and the equivalence proved by kardashev provide that
inequality for this registry's definition of a sorting network.
-/

namespace LeapsInBounds.Proofs.SortingNetworkVanVoorhis

open LeapsInBounds.SortingNetwork

/-- A positive certified lower bound lifts by the ceiling of log₂(n+1)
when one wire is added. -/
public theorem step (n s : ℕ) (h : SizeLowerBound n (s+1)) :
    SizeLowerBound (n+1) (s + _root_.Sorting.clog2 (n+1) + 1) :=
  (_root_.Bridge.lower_iff (n+1) _).mp fun net =>
    (_root_.Bridge.lower_iff n s).mpr h (SortingNetworkSearch.vv n s net)

/-- Additional comparisons forced when moving through a sequence of widths. -/
public def additional (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => additional n k + _root_.Sorting.clog2 (n+k+1)

/-- Transport any positive certificate across several widths. -/
public theorem lift_bound (n s k : ℕ) (h : SizeLowerBound n (s+1)) :
    SizeLowerBound (n+k) (s + additional n k + 1) := by
  induction k with
  | zero => simpa [additional] using h
  | succ k ih =>
    simpa [additional,Nat.add_assoc] using step (n+k) (s+additional n k) ih

/-- At width 32, start from the integrated 19-comparator bound at width 8. -/
public theorem lower_32 : SizeLowerBound 32 131 :=
  lift_bound 8 18 24 SortingNetworkSearch.size_8

/-- The historical one-value lower bound on nine wires. -/
public theorem lower_9 : SizeLowerBound 9 23 :=
  step 8 18 SortingNetworkSearch.size_8

/-- Historical one-value bounds for the intermediate widths. -/
public theorem lower_10 : SizeLowerBound 10 27 :=
  lift_bound 8 18 2 SortingNetworkSearch.size_8

public theorem lower_11 : SizeLowerBound 11 31 :=
  lift_bound 8 18 3 SortingNetworkSearch.size_8

public theorem lower_12 : SizeLowerBound 12 35 :=
  lift_bound 8 18 4 SortingNetworkSearch.size_8

public theorem lower_13 : SizeLowerBound 13 39 :=
  lift_bound 8 18 5 SortingNetworkSearch.size_8

public theorem lower_14 : SizeLowerBound 14 43 :=
  lift_bound 8 18 6 SortingNetworkSearch.size_8

public theorem lower_15 : SizeLowerBound 15 47 :=
  lift_bound 8 18 7 SortingNetworkSearch.size_8

public theorem lower_16 : SizeLowerBound 16 51 :=
  lift_bound 8 18 8 SortingNetworkSearch.size_8

end LeapsInBounds.Proofs.SortingNetworkVanVoorhis
