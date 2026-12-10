module

public import LeapsInBounds.Proofs.AffineSimple.Relabel
import Mathlib.Tactic

/-! # The twenty triple signs of six lines in general position

The first ten triples use only labels 0 through 4. Each remaining
triple contains the sixth label. The first five packet conditions
therefore constrain the first ten bits alone.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.AffineGeneralSix

open AffineSimple

abbrev Word := Fin 20 → Bool
abbrev Signs := AffineSimple.Signs 6
abbrev G := AffineLineSweep.Graphs 6

def triples : Fin 20 → Triple 6 :=
  ![(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4),(0,1,5),(0,2,5),(0,3,5),(0,4,5),(1,2,5),(1,3,5),(1,4,5),(2,3,5),(2,4,5),(3,4,5)]

abbrev accepts := AffineSimple.accepts triples
noncomputable abbrev word := AffineSimple.word triples

theorem word_patterns (g : G) (mono : StrictMono (X g))
    (nz : ∀ i j k,i<j → j<k → offset g i j k≠0) :
    g.patterns = {s | accepts (word g) s} :=
  AffineSimple.word_patterns triples (by decide) (by decide) (by decide) g mono nz

def baseConsistent (w : Word) : Prop :=
  steps (w 0) (w 1) (w 3) (w 6) ∧
  steps (w 0) (w 2) (w 4) (w 7) ∧
  steps (w 1) (w 2) (w 5) (w 8) ∧
  steps (w 3) (w 4) (w 5) (w 9) ∧
  steps (w 6) (w 7) (w 8) (w 9)

def extConsistent (w : Word) : Prop :=
  steps (w 0) (w 10) (w 11) (w 14) ∧
  steps (w 1) (w 10) (w 12) (w 15) ∧
  steps (w 2) (w 10) (w 13) (w 16) ∧
  steps (w 3) (w 11) (w 12) (w 17) ∧
  steps (w 4) (w 11) (w 13) (w 18) ∧
  steps (w 5) (w 12) (w 13) (w 19) ∧
  steps (w 6) (w 14) (w 15) (w 17) ∧
  steps (w 7) (w 14) (w 16) (w 18) ∧
  steps (w 8) (w 15) (w 16) (w 19) ∧
  steps (w 9) (w 17) (w 18) (w 19)

theorem word_consistent (g : G) (mono : StrictMono (X g)) :
    baseConsistent (word g) ∧ extConsistent (word g) := by
  exact ⟨⟨packet g mono 0 1 2 3 (by decide) (by decide) (by decide),
    packet g mono 0 1 2 4 (by decide) (by decide) (by decide),
    packet g mono 0 1 3 4 (by decide) (by decide) (by decide),
    packet g mono 0 2 3 4 (by decide) (by decide) (by decide),
    packet g mono 1 2 3 4 (by decide) (by decide) (by decide)⟩,
    ⟨packet g mono 0 1 2 5 (by decide) (by decide) (by decide),
    packet g mono 0 1 3 5 (by decide) (by decide) (by decide),
    packet g mono 0 1 4 5 (by decide) (by decide) (by decide),
    packet g mono 0 2 3 5 (by decide) (by decide) (by decide),
    packet g mono 0 2 4 5 (by decide) (by decide) (by decide),
    packet g mono 0 3 4 5 (by decide) (by decide) (by decide),
    packet g mono 1 2 3 5 (by decide) (by decide) (by decide),
    packet g mono 1 2 4 5 (by decide) (by decide) (by decide),
    packet g mono 1 3 4 5 (by decide) (by decide) (by decide),
    packet g mono 2 3 4 5 (by decide) (by decide) (by decide)⟩⟩

end LeapsInBounds.Proofs.AffineGeneralSix
