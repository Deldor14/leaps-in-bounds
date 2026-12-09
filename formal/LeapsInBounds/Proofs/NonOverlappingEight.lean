module

public import LeapsInBounds.Proofs.NonOverlappingClasses
import Mathlib.Tactic

/-!
# Binary non-overlapping codes of length 8

Chee, Kiah, Purkayastha and Wang report the optimum 8 in Table I of
*Cross-Bifix-Free Codes Within a Constant Factor of Optimality*.
The rows below list the words starting with zero, in most-significant-bit-first
order. The common checker includes their bitwise complements in the same row.
-/

namespace LeapsInBounds.Proofs.NonOverlappingEight

open LeapsInBounds.NonOverlappingCode

private def representatives : Fin 8 → List (BitVec 8) := ![
  [0b00000001, 0b00000101, 0b00001011, 0b00010111, 0b00101111, 0b01011111, 0b01111111],
  [0b00000011, 0b00000111, 0b00001111, 0b00011111, 0b00111111],
  [0b00001101, 0b00011011, 0b00110111, 0b01000011, 0b01101111],
  [0b00001001, 0b00010011, 0b00100111, 0b00111101, 0b01001111],
  [0b00010101, 0b00101011, 0b01010111],
  [0b00011101, 0b00100011, 0b00111011, 0b01000111],
  [0b00011001, 0b00100101, 0b00101101, 0b01001011, 0b01011011, 0b01100111],
  [0b00110101, 0b01010011]]

public theorem upper : UpperBound 8 8 :=
  NonOverlappingClasses.upper_of_check representatives (by decide)

end LeapsInBounds.Proofs.NonOverlappingEight
