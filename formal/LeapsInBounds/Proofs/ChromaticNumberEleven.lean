module

public import LeapsInBounds.Proofs.ChromaticParityRounding
import Mathlib.Tactic

/-! # A 177147-coloring of eleven-dimensional Euclidean space

Arman, Bondarenko, Prymak and Radchenko, *Upper bounds on chromatic
number of Eⁿ in low dimensions*, Theorem 2, prove the bound `3^n` in
dimensions up to 38. Here the lattice uses the half-shift on the first
ten coordinates and ordinary integer rounding on the last coordinate. -/

namespace LeapsInBounds.Proofs.ChromaticNumberEleven

open Finset ChromaticTripleLattice ChromaticParityGrid

public theorem upper : ChromaticNumberSpace.UpperBound 11 177147 := by
  let A : Finset (Fin 11) := univ.erase (Fin.last 10)
  apply upper_of_cover (lattice A) (four_mem A) (by norm_num : (0:ℝ) < 113/20)
  · exact shortest (by decide : Even A.card) (by decide)
  · intro p
    convert covering A (by decide) (by decide) (by decide) (by decide) p using 2
    norm_num

end LeapsInBounds.Proofs.ChromaticNumberEleven
