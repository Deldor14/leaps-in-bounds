module

public import LeapsInBounds.Proofs.SquarePackingCenter
public import LeapsInBounds.Proofs.SquarePackingArchive.Square7

/-! # The sharp lower bound for packing seven unit squares -/

@[expose] public section

namespace LeapsInBounds.Proofs.SquarePackingSeven

open SquarePacking SquarePackingArchive

theorem lower_seven : SqrtLowerBound 7 9 := by
  change LowerBound 7 (Real.sqrt 9)
  rw [show Real.sqrt 9 = 3 by norm_num]
  exact SquarePackingCenter.of_frame_lower Records.Square7.s7_lower_bound

end LeapsInBounds.Proofs.SquarePackingSeven
