module

public import LeapsInBounds.Proofs.AffineGeneralFive.Triples
public import LeapsInBounds.Proofs.AffineSimple.Packets
import Mathlib.Tactic

/-! # The rank-three signotope condition on four ordered directions

The second divided differences of four points, taken three at a time
in lexicographic order, form a monotone sequence in one direction or
the other. This forces at most one change of sign.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.AffineGeneralFive

abbrev Word := Fin 10 → Bool
def triples : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
  ![(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]

export AffineSimple (steps packet)

def consistent (w : Word) : Prop :=
  steps (w 0) (w 1) (w 3) (w 6) ∧ steps (w 0) (w 2) (w 4) (w 7) ∧
  steps (w 1) (w 2) (w 5) (w 8) ∧ steps (w 3) (w 4) (w 5) (w 9) ∧
  steps (w 6) (w 7) (w 8) (w 9)

abbrev accepts := AffineSimple.accepts triples
noncomputable abbrev word := AffineSimple.word triples

theorem word_patterns (g : G) (mono : StrictMono (X g))
    (nz : ∀ i j k,i<j → j<k → offset g i j k≠0) :
    g.patterns = {s | accepts (word g) s} :=
  AffineSimple.word_patterns triples (by decide) (by decide) (by decide) g mono nz

theorem word_consistent (g : G) (mono : StrictMono (X g)) : consistent (word g) := by
  exact ⟨packet g mono 0 1 2 3 (by decide) (by decide) (by decide),
    packet g mono 0 1 2 4 (by decide) (by decide) (by decide),
    packet g mono 0 1 3 4 (by decide) (by decide) (by decide),
    packet g mono 0 2 3 4 (by decide) (by decide) (by decide),
    packet g mono 1 2 3 4 (by decide) (by decide) (by decide)⟩

end LeapsInBounds.Proofs.AffineGeneralFive
