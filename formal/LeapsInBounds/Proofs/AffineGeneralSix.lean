module

public import LeapsInBounds.Proofs.AffineGeneralSix.Classification
import Mathlib.Tactic

/-! # Six affine lines in general position have at most 43 types

This certifies the six-line count in the enumeration attributed to
R. Klee (1938) by G. Ringel (1956). After choosing a generic sweep
direction, Helly's theorem reconstructs the covectors from twenty triple
signs. The four-label packet identities and signed relabeling certificates
reduce all consistent masks to 43 classes.
-/

namespace LeapsInBounds.Proofs.AffineGeneralSix

open LineArrangement AffineSimple

private theorem classify (A : Arrangement 6) (general : A.IsGeneral) :
    ∃ k, Rel {s | accepts (pairWord (representatives k)) s} A.covectors := by
  obtain ⟨g,model⟩ := AffineLineSweep.model A
  obtain ⟨mono,nog⟩ := general_graph g model general
  have P := word_patterns g mono (offset_ne g mono nog)
  obtain ⟨lo,hi⟩ := word_consistent g mono
  obtain ⟨k,h⟩ := classify_word (word g) lo hi
  have link : AffineSimple.Rel g.patterns A.covectors := model
  rw [P] at link
  exact ⟨k,h.trans link⟩

public theorem upper : GeneralUpperBound 6 43 := by
  intro A hA
  choose k h using fun i => classify (A i) (hA i)
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by decide)
  exact ⟨i,j,hij,(h i).symm.trans (eq.symm ▸ h j)⟩

end LeapsInBounds.Proofs.AffineGeneralSix
