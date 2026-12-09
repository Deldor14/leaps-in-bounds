module

public import LeapsInBounds.Proofs.SquarePackingCenter
public import LeapsInBounds.Proofs.SquarePackingArchive.Square34

/-! # The optimal square container for 34 unit squares -/

@[expose] public section

namespace LeapsInBounds.Proofs.SquarePackingThirtyFour

open SquarePacking SquarePackingArchive

theorem lower_thirtyfour : SqrtLowerBound 34 36 := by
  change LowerBound 34 (Real.sqrt 36)
  rw [show Real.sqrt 36 = 6 by norm_num]
  exact SquarePackingCenter.of_frame_lower Records.Square34.s34_lower_bound

theorem lower_thirtyfive : SqrtLowerBound 35 36 :=
  SquarePackingCenter.lower_of_le_count (by decide : 34 ≤ 35) lower_thirtyfour

end LeapsInBounds.Proofs.SquarePackingThirtyFour
