module

public import LeapsInBounds.Proofs.SquarePackingCenter
public import LeapsInBounds.Proofs.SquarePackingArchive.Square24

/-! # The sharp lower bound for packing 24 unit squares -/

@[expose] public section

namespace LeapsInBounds.Proofs.SquarePackingTwentyFour

open SquarePacking SquarePackingArchive

theorem lower_twentyfour : SqrtLowerBound 24 25 := by
  change LowerBound 24 (Real.sqrt 25)
  rw [show Real.sqrt 25 = 5 by norm_num]
  exact SquarePackingCenter.of_frame_lower Records.Square24.s24_lower_bound

end LeapsInBounds.Proofs.SquarePackingTwentyFour
