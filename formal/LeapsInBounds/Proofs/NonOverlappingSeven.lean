module

public import LeapsInBounds.Statements.NonOverlappingCode
import Mathlib.Tactic

/-!
# Five classes of binary words of length seven

Chee, Kiah, Purkayastha and Wang report the exact optimum five in
*Cross-Bifix-Free Codes Within a Constant Factor of Optimality* (Table I).
The certificate below partitions the unbordered words into five classes.
Any two different words in the same class overlap in at least one direction.
-/

namespace LeapsInBounds.Proofs.NonOverlappingSeven

open LeapsInBounds.NonOverlappingCode

private abbrev Word := Fin 7 → Fin 2
private abbrev Bits := BitVec 7

private def word (x : Bits) (i : Fin 7) : Fin 2 := if x.getMsbD i.val then 1 else 0
private def pack (u : Word) : Bits :=
  BitVec.ofBoolListBE [u 0 == 1, u 1 == 1, u 2 == 1, u 3 == 1, u 4 == 1, u 5 == 1, u 6 == 1]

private theorem word_pack (u : Word) : word (pack u) = u := by
  funext i
  fin_cases i <;> simp [word, pack] <;> split <;> omega

/-- Try each of the six possible nonempty proper prefix lengths. -/
private def overlapsB (x y : Bits) : Bool :=
  (List.range 6).any fun k =>
    (List.range (k+1)).all fun i => x.getMsbD i == y.getMsbD (7-(k+1)+i)

private theorem sound {x y : Bits} (h : overlapsB x y = true) : Overlaps (word x) (word y) := by
  obtain ⟨k, hk, hi⟩ := List.any_eq_true.mp h
  have hk' : k < 6 := List.mem_range.mp hk
  refine ⟨k+1, by omega, by omega, ?_⟩
  intro i hlt
  have eq := beq_iff_eq.mp (List.all_eq_true.mp hi i (List.mem_range.mpr hlt))
  simp [word, eq]

/-- Words starting with zero, in ordinary most-significant-bit-first notation. -/
private def representatives : Fin 5 → List Bits := ![
  [0b0000001, 0b0000011, 0b0000111, 0b0001111, 0b0011111, 0b0111111],
  [0b0000101, 0b0001011, 0b0010111, 0b0101111],
  [0b0001001, 0b0010011, 0b0011101, 0b0100111],
  [0b0001101, 0b0011011, 0b0100011, 0b0110111],
  [0b0010101, 0b0101011]]

private def row (c : Fin 5) : List Bits :=
  representatives c ++ (representatives c).map (fun x => ~~~x)

private theorem covered :
    (List.finRange 128).all (fun a =>
      let x : Bits := BitVec.ofFin a
      overlapsB x x || (List.finRange 5).any (fun c => (row c).contains x)) = true := by
  decide

private theorem compatible_classes :
    (List.finRange 5).all (fun c => (row c).all fun x => (row c).all fun y =>
      x == y || overlapsB x y || overlapsB y x) = true := by
  decide

/-- Each codeword has a class, and a code contains at most one word of each class. -/
public theorem upper : UpperBound 7 5 := by
  classical
  intro C hC
  have belongs (u : C) : ∃ c, pack u.val ∈ row c := by
    have h := List.all_eq_true.mp covered (pack u.val).toFin (by simp)
    change (overlapsB (pack u.val) (pack u.val) || _) = true at h
    rcases Bool.or_eq_true_iff.mp h with self | other
    · exact False.elim (hC _ u.property _ u.property (by simpa [word_pack] using sound self))
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp other
      exact ⟨c, List.contains_iff_mem.mp hc⟩
  choose color member using belongs
  have inj : Function.Injective color := by
    intro u v he
    have first := List.all_eq_true.mp compatible_classes (color u) (by simp)
    have second := List.all_eq_true.mp first (pack u.val) (member u)
    have last := List.all_eq_true.mp second (pack v.val) (he ▸ member v)
    rcases Bool.or_eq_true_iff.mp last with h | h
    · rcases Bool.or_eq_true_iff.mp h with eq | uv
      · apply Subtype.ext
        simpa [word_pack] using congrArg word (beq_iff_eq.mp eq)
      · exact False.elim (hC _ u.property _ v.property (by simpa [word_pack] using sound uv))
    · exact False.elim (hC _ v.property _ u.property (by simpa [word_pack] using sound h))
  simpa using Fintype.card_le_of_injective color inj

end LeapsInBounds.Proofs.NonOverlappingSeven
