module

public import LeapsInBounds.Statements.Folding
import LeapsInBounds.Proofs.MapFoldingIntervals

namespace LeapsInBounds.Proofs.StampFoldingEleven

open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals

/-- Count each cyclic stack once by placing stamp zero at height zero. -/
private theorem normalized_count :
    countGaps ((schedule (rules 1 11) 1 10).map (·.map packRule)) 1 0 16 = 4210 := by
  decide +kernel

/-- Each normalized stack has eleven choices of cut. -/
public theorem upper_eleven : StampUpperBound 11 46310 := by
  change count 1 11 ≤ 46310
  rw [count_intervals 1 11 (by decide) (by decide), normalized_count]

end LeapsInBounds.Proofs.StampFoldingEleven
