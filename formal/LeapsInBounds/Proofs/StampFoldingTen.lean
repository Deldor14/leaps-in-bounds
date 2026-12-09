module

public import LeapsInBounds.Statements.Folding
import LeapsInBounds.Proofs.MapFoldingIntervals

namespace LeapsInBounds.Proofs.StampFoldingTen

open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals

/-- In the cyclic normalization the first stamp has height zero. -/
private theorem normalized_count :
    countGaps ((schedule (rules 1 10) 1 9).map (·.map packRule)) 1 0 16 = 1406 := by
  decide +kernel

/-- Restoring the ten possible cuts bounds the number of linear stack orders. -/
public theorem upper_ten : StampUpperBound 10 14060 := by
  change count 1 10 ≤ 14060
  rw [count_intervals 1 10 (by decide) (by decide), normalized_count]

end LeapsInBounds.Proofs.StampFoldingTen
