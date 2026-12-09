module

public import LeapsInBounds.Proofs.SquarePackingCenter
public import LeapsInBounds.Proofs.SquarePackingArchive.Square15

/-! # The sharp lower bound for packing 15 unit squares -/

@[expose] public section

namespace LeapsInBounds.Proofs.SquarePackingFifteen

open SquarePacking SquarePackingArchive

theorem lower_fifteen : SqrtLowerBound 15 16 := by
  change LowerBound 15 (Real.sqrt 16)
  rw [show Real.sqrt 16 = 4 by norm_num]
  exact SquarePackingCenter.of_frame_lower Records.Square15.s15_lower_bound

end LeapsInBounds.Proofs.SquarePackingFifteen
