module

public import LeapsInBounds.Proofs.SquarePackingCenter
public import LeapsInBounds.Proofs.SquarePackingArchive.Square46

/-! # Bentz's lower bound for packing 46 unit squares -/

@[expose] public section

namespace LeapsInBounds.Proofs.SquarePackingFortySix

open SquarePacking SquarePackingArchive

theorem lower_fortysix : SqrtLowerBound 46 49 := by
  change LowerBound 46 (Real.sqrt 49)
  rw [show Real.sqrt 49 = 7 by norm_num]
  exact SquarePackingCenter.of_frame_lower Records.Square46.s46_ge_seven

theorem lower_fortyseven : SqrtLowerBound 47 49 :=
  SquarePackingCenter.lower_of_le_count (by decide : 46 ≤ 47) lower_fortysix

theorem lower_fortyeight : SqrtLowerBound 48 49 :=
  SquarePackingCenter.lower_of_le_count (by decide : 46 ≤ 48) lower_fortysix

end LeapsInBounds.Proofs.SquarePackingFortySix
