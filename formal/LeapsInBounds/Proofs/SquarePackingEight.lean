module

public import LeapsInBounds.Proofs.SquarePackingCenter
public import LeapsInBounds.Proofs.SquarePackingArchive.Square8

/-!
# Eight unit squares require a container of side at least three

Friedman's seven points are unavoidable for a unit square in a container of
side three. We transfer the coordinate proof from chelokot's archive to the
affine-isometry packing model used by Leaps.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.SquarePackingEight

open SquarePacking SquarePackingArchive

theorem lower_eight : SqrtLowerBound 8 9 := by
  change LowerBound 8 (Real.sqrt 9)
  rw [show Real.sqrt 9 = 3 by norm_num]
  exact SquarePackingCenter.of_frame_lower
    (lowerBound_succ_of_unavoidable Records.Square8.points_unavoidable)

end LeapsInBounds.Proofs.SquarePackingEight
