module

public import LeapsInBounds.Proofs.ChromaticParityRounding
import Mathlib.Tactic

/-! # A 531441-coloring of twelve-dimensional Euclidean space

Specialize the even-sum lattice covering and its modulo-three coloring
to the half-integral shift in every coordinate. -/

namespace LeapsInBounds.Proofs.ChromaticNumberTwelve

open Finset ChromaticTripleLattice ChromaticParityGrid

public theorem upper : ChromaticNumberSpace.UpperBound 12 531441 := by
  let A : Finset (Fin 12) := univ
  apply upper_of_cover (lattice A) (four_mem A) (by norm_num : (0:ℝ) < 113/20)
  · exact shortest (by decide : Even A.card) (by decide)
  · intro p
    convert covering A (by decide) (by decide) (by decide) (by decide) p using 2
    norm_num

end LeapsInBounds.Proofs.ChromaticNumberTwelve
