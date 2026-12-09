module

public import LeapsInBounds.Proofs.NonOverlappingClasses
import Mathlib.Tactic

/-!
# Binary non-overlapping codes of length 7

Chee, Kiah, Purkayastha and Wang report the optimum 5 in Table I of
*Cross-Bifix-Free Codes Within a Constant Factor of Optimality*.
The rows below list the words starting with zero, in most-significant-bit-first
order. The common checker includes their bitwise complements in the same row.
-/

namespace LeapsInBounds.Proofs.NonOverlappingSeven

open LeapsInBounds.NonOverlappingCode

private def representatives : Fin 5 → List (BitVec 7) := ![
  [0b0000001, 0b0000011, 0b0000111, 0b0001111, 0b0011111, 0b0111111],
  [0b0000101, 0b0001011, 0b0010111, 0b0101111],
  [0b0001001, 0b0010011, 0b0011101, 0b0100111],
  [0b0001101, 0b0011011, 0b0100011, 0b0110111],
  [0b0010101, 0b0101011]]

public theorem upper : UpperBound 7 5 :=
  NonOverlappingClasses.upper_of_check representatives (by decide)

end LeapsInBounds.Proofs.NonOverlappingSeven
