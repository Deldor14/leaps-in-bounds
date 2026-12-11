module

public import LeapsInBounds.Proofs.AffineGeneralFive.Cases
import Mathlib.Tactic

/-! # Five affine lines in general position have at most six types

This certifies the five-line count in the enumeration attributed to
R. Klee (1938) by G. Ringel (1956). After choosing a generic sweep
direction, Helly's theorem reconstructs the covectors from ten triple
signs. The four-label packet identities and signed relabeling certificates
reduce all consistent masks to six classes.
-/

namespace LeapsInBounds.Proofs.AffineGeneralFive

open LineArrangement

private theorem classify (A : Arrangement 5) (general : A.IsGeneral) :
    ∃ k, Rel {s | accepts (representatives k) s} A.covectors := by
  obtain ⟨g,model⟩ := AffineLineSweep.model A
  obtain ⟨mono,nog⟩ := general_graph g model general
  have P := word_patterns g mono (offset_ne g mono nog)
  obtain ⟨k,h⟩ := classify_word (word g) (word_consistent g mono)
  have link : Rel g.patterns A.covectors := model
  rw [P] at link
  exact ⟨k,h.trans link⟩

public theorem upper : GeneralUpperBound 5 6 := by
  intro A hA
  choose k h using fun i => classify (A i) (hA i)
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by decide)
  exact ⟨i,j,hij,(h i).symm.trans (eq.symm ▸ h j)⟩

end LeapsInBounds.Proofs.AffineGeneralFive
