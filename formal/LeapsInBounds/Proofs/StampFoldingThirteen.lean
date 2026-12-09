module

public import LeapsInBounds.Statements.Folding
import LeapsInBounds.Proofs.MapFoldingIntervals

namespace LeapsInBounds.Proofs.StampFoldingThirteen

open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals

private def table := (schedule (rules 1 13) 1 12).map (·.map packRule)

/-- Count completions of an encoded five-stamp prefix. -/
private def completions (child : ℕ) := countGaps (table.drop 4) 5 child 1048576

private theorem subtotal_74560 : completions 74560 = 4948 := by decide +kernel
private theorem subtotal_136000 : completions 136000 = 3456 := by decide +kernel
private theorem subtotal_266800 : completions 266800 = 3119 := by decide +kernel
private theorem subtotal_143680 : completions 143680 = 2527 := by decide +kernel
private theorem subtotal_205120 : completions 205120 = 4639 := by decide +kernel
private theorem subtotal_144400 : completions 144400 = 4639 := by decide +kernel
private theorem subtotal_205840 : completions 205840 = 2527 := by decide +kernel
private theorem subtotal_82720 : completions 82720 = 3119 := by decide +kernel
private theorem subtotal_213520 : completions 213520 = 3456 := by decide +kernel
private theorem subtotal_274960 : completions 274960 = 4948 := by decide +kernel

/-- Cutting the insertion tree after four insertions gives ten disjoint counts. -/
private theorem normalized_count : countGaps table 1 0 16 = 37378 := by
  have split := countGaps_split (table.take 4) (table.drop 4) 1 0 16
  rw [List.take_append_drop] at split
  have frontier_eq : frontier (table.take 4) 1 0 16 =
      [74560, 136000, 266800, 143680, 205120, 144400, 205840, 82720, 213520, 274960] := by decide +kernel
  have length_eq : (table.take 4).length = 4 := by decide +kernel
  rw [split, frontier_eq, length_eq]
  change ([74560, 136000, 266800, 143680, 205120, 144400, 205840, 82720, 213520, 274960].map completions).sum = 37378
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    subtotal_74560, subtotal_136000, subtotal_266800, subtotal_143680, subtotal_205120,
    subtotal_144400, subtotal_205840, subtotal_82720, subtotal_213520, subtotal_274960]
  decide

/-- Each cyclic stack produces 13 linear orders by choosing its cut. -/
public theorem upper_thirteen : StampUpperBound 13 485914 := by
  exact Nat.le_of_eq (count_from_table 1 13 (by decide) (by decide)
    table 37378 485914 rfl normalized_count (by decide))

end LeapsInBounds.Proofs.StampFoldingThirteen
