module

public import LeapsInBounds.Proofs.SquarePackingArchive.StaggeredLattice

/-!
Adapted from chelokot/square-packing-archive, Records/Square23.lean at
`e1e9ef5de4cf419f62cd7971f7a8faaffaa7771e`. The archive credits GPT 6 Astra
with the Lean formalization. The accompanying Apache-2.0 LICENSE applies.
-/

@[expose] public section

namespace SquarePackingArchive.Records.Square23

noncomputable def lattice : StaggeredLattice 4 3 2 where
  evenHeight row := 9 / 10 + 2 * (row : ℝ) * (4 / 5)
  oddHeight row := 9 / 10 + (2 * (row : ℝ) + 1) * (4 / 5)

lemma strict_unavoidable (square : PlacedSquare) (strict : square.StrictFits ((4 : ℝ) + 1)) :
    lattice.HasPoint square := by
  by_cases bottom : square.center.y ≤ 9 / 10
  · apply lattice.bottom_even strict.fits (by norm_num) 0
    · norm_num [lattice]
      exact le_trans (by norm_num) rationalStripHeight_le_sqrt_two_sub_half
    · simpa [lattice] using bottom
  by_cases top : 5 - (9 / 10) ≤ square.center.y
  · apply lattice.top_even strict.fits (by norm_num) 2
    · norm_num [lattice]
      exact le_trans (by norm_num) rationalStripHeight_le_sqrt_two_sub_half
    · norm_num [lattice]
      linarith
  by_cases band0 : square.center.y ≤ 17 / 10
  · apply lattice.band_has_latticePoint strict 0 0 ((square.center.y - (9 / 10)) / (4 / 5))
    all_goals norm_num [lattice] <;> linarith
  by_cases band1 : square.center.y ≤ 5 / 2
  · apply lattice.band_has_latticePoint strict 1 0 (((5 / 2) - square.center.y) / (4 / 5))
    all_goals norm_num [lattice] <;> linarith
  by_cases band2 : square.center.y ≤ 33 / 10
  · apply lattice.band_has_latticePoint strict 1 1 ((square.center.y - (5 / 2)) / (4 / 5))
    all_goals norm_num [lattice] <;> linarith
  · apply lattice.band_has_latticePoint strict 2 1 (((5 - (9 / 10)) - square.center.y) / (4 / 5))
    all_goals norm_num [lattice] <;> linarith

theorem s23_lower_bound : IsLowerBound 23 5 := by
  convert lattice.lowerBound strict_unavoidable using 1; norm_num

end SquarePackingArchive.Records.Square23
