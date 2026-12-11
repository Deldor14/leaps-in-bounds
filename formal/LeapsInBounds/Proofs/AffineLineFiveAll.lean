module

public import LeapsInBounds.Proofs.AffineLineFiveAll.Catalog
import Mathlib.Tactic

/-! # At most 47 types of arrangements of five affine lines

Finschi (2001), Table 8.1 and Figure 8.4, counts 46 essential
dissection types on five lines. Including the all-parallel type gives
47. The proof covers all cases together using Helly's theorem and
the signs and parallel directions of the ordered line triples. -/

namespace LeapsInBounds.Proofs.AffineLineFiveAll

open LineArrangement

private theorem type_of (A : Arrangement 5) : ∃ k : Fin 47,
    AffineSimple.Rel {s | accepts (representative k) s} A.covectors := by
  obtain ⟨g,model⟩ := AffineLineSweep.model A
  obtain ⟨m,w,hw,eq⟩ := encode g
  obtain ⟨k,rel⟩ := classify m w hw
  have link : AffineSimple.Rel g.patterns A.covectors := model
  rw [eq] at link
  exact ⟨k,rel.trans link⟩

public theorem upper : UpperBound 5 47 := by
  intro A _
  choose k h using fun i => type_of (A i)
  obtain ⟨i,j,hij,equal⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by decide)
  exact ⟨i,j,hij,(h i).symm.trans (equal.symm ▸ h j)⟩

end LeapsInBounds.Proofs.AffineLineFiveAll
