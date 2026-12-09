module

public import LeapsInBounds.Proofs.SquarePackingCenter
public import LeapsInBounds.Proofs.SquarePackingArchive.Square23

/-! # The optimal square container for 23 unit squares -/

@[expose] public section

namespace LeapsInBounds.Proofs.SquarePackingTwentyThree

open SquarePacking SquarePackingArchive

theorem lower_twentythree : SqrtLowerBound 23 25 := by
  change LowerBound 23 (Real.sqrt 25)
  rw [show Real.sqrt 25 = 5 by norm_num]
  exact SquarePackingCenter.of_frame_lower Records.Square23.s23_lower_bound

end LeapsInBounds.Proofs.SquarePackingTwentyThree
