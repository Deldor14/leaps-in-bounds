module

public import LeapsInBounds.Proofs.HeilbronnTriangleFour

/-!
# Soifer's five-point bound in a triangle

With at most four hull vertices, triangulation produces at least four triangles
with disjoint interiors. With five hull vertices, four successive vertices
are in strictly convex order and the four-point convex bound applies.
This certifies the historical one-quarter bound recorded for Soifer (1988).
-/

namespace LeapsInBounds.Proofs.HeilbronnTriangleFive

open LeapsInBounds.Heilbronn

public theorem upper : TriangleRadicalUpperBound 5 [(1, 1)] 4 := by
  intro b x hs
  change b ≤ LeapsInBounds.radical [(1,1)] 4 / 2
  rw [show LeapsInBounds.radical [(1,1)] 4 / 2 = 1/8 by norm_num [LeapsInBounds.radical]]
  rcases le_or_gt b 0 with hb | hb
  · linarith
  obtain ⟨h₃,h₅,htri,-⟩ := HeilbronnHull.Heilbronn.triangle_le_hull (n := 5) (by decide) hb (x := x) hs
  rcases lt_or_eq_of_le h₅ with h | h
  · interval_cases hval : HeilbronnHull.hullCount x <;> norm_num [hval] at htri ⊢ <;> linarith
  have nc := HeilbronnHull.Heilbronn.noThreeCollinear_of_spread hb (x := x)
    (show HeilbronnHull.Heilbronn.IsSpread _ b x from hs)
  have ex := HeilbronnHull.exists_hull_chain x (by decide) nc
  rw [h] at ex
  obtain ⟨f,hf,hchain⟩ := ex
  obtain ⟨g,hg,hseq⟩ := hchain.exists_seq (by decide)
  let e := Fin.castLEEmb (by decide : 4 ≤ 5)
  let v : Fin 4 ↪ Fin 5 := e.trans ⟨f ∘ g,hf.comp hg⟩
  apply HeilbronnTriangleFour.convex_subset_upper hs v
  exact fun i j k hij hjk => hseq (e i) (e j) (e k) hij hjk

end LeapsInBounds.Proofs.HeilbronnTriangleFive
