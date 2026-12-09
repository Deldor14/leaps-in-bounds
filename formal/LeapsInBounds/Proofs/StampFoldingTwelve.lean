module

public import LeapsInBounds.Statements.Folding
import LeapsInBounds.Proofs.MapFoldingIntervals

namespace LeapsInBounds.Proofs.StampFoldingTwelve

open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals

/-- Insertion into the permitted gaps counts the stacks with the first height fixed. -/
private theorem normalized_count :
    countGaps ((schedule (rules 1 12) 1 11).map (·.map packRule)) 1 0 16 = 12198 := by
  decide +kernel

/-- Cutting a normalized stack at each of its twelve heights restores the linear orders. -/
public theorem upper_twelve : StampUpperBound 12 146376 := by
  change count 1 12 ≤ 146376
  rw [count_intervals 1 12 (by decide) (by decide), normalized_count]

end LeapsInBounds.Proofs.StampFoldingTwelve
