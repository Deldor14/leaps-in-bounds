module

public import LeapsInBounds.Proofs.RectilinearCrossingFive
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# Counting crossings after deleting one vertex

Each crossing survives the deletion of any vertex other than its four endpoints.
For six points, each of the six five-point drawings has a crossing, and each
crossing occurs in two drawings. The bound of three is listed by Leaps in Bounds
via F. Harary and A. Hill, *On the number of crossings in a complete graph* (1963).
-/

namespace LeapsInBounds.Proofs.RectilinearCrossingDeletion

open RectilinearCrossing Finset

private abbrev Quad (n : ℕ) := Fin n × Fin n × Fin n × Fin n

private def vertices {n : ℕ} (q : Quad n) : Finset (Fin n) :=
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

private theorem four_vertices {n : ℕ} {p : Fin n → ℝ × ℝ} {q : Quad n}
    (hq : q ∈ crossingPairs p) : (vertices q).card = 4 := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨hab, hcd, hac, hbc, hbd, _⟩ := hq
  change a < b at hab
  change c < d at hcd
  change a < c at hac
  change b ≠ c at hbc
  change b ≠ d at hbd
  simp [vertices, hab.ne, hac.ne, (hac.trans hcd).ne, hbc, hbd, hcd.ne]

/-- Every deletion of a vertex preserves at least the lower bound for `n` points.
Each crossing of the original drawing survives exactly `n + 1 - 4` deletions. -/
public theorem deletion_count {n m : ℕ} (hm : LowerBound n m)
    (p : Fin (n + 1) → ℝ × ℝ) (hp : GeneralPosition p) :
    (n + 1) * m ≤ crossings p * (n + 1 - 4) := by
  classical
  let C := (crossingPairs p).toFinset
  let survives (i : Fin (n + 1)) (q : Quad (n + 1)) := i ∉ vertices q
  have above (i : Fin (n + 1)) : m ≤ (C.bipartiteAbove survives i).card := by
    let e := i.succAboveOrderEmb
    let r := p ∘ e
    have hr : GeneralPosition r :=
      ⟨hp.1.comp e.injective, fun a b c hab hac hbc =>
        hp.2 _ _ _ (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc)⟩
    have low := hm r hr
    rw [crossings, Set.ncard_eq_toFinset_card'] at low
    let f := e.toEmbedding.prodMap (e.toEmbedding.prodMap (e.toEmbedding.prodMap e.toEmbedding))
    apply low.trans (card_le_card_of_injOn f ?_ f.injective.injOn)
    rintro ⟨a, b, c, d⟩ hq
    have h := Set.mem_toFinset.mp hq
    obtain ⟨hab, hcd, hac, hbc, hbd, meet⟩ := h
    change (e a, e b, e c, e d) ∈ C.bipartiteAbove survives i
    rw [mem_bipartiteAbove]
    refine ⟨Set.mem_toFinset.mpr ?_, ?_⟩
    · exact ⟨e.strictMono hab, e.strictMono hcd, e.strictMono hac, e.injective.ne hbc,
        e.injective.ne hbd, meet⟩
    · change i ∉ ({i.succAbove a, i.succAbove b, i.succAbove c, i.succAbove d} : Finset _)
      simp [eq_comm (a := i)]
  have below (q : Quad (n + 1)) (hq : q ∈ C) :
      (univ.bipartiteBelow survives q).card ≤ n + 1 - 4 := by
    have same : univ.bipartiteBelow survives q = univ \ vertices q := by
      ext i
      simp [mem_bipartiteBelow, survives]
    rw [same, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      four_vertices (Set.mem_toFinset.mp hq)]
  have h := card_mul_le_card_mul (s := univ) (t := C) survives (fun i _ => above i) below
  simpa [C, crossings, Set.ncard_eq_toFinset_card'] using h

/-- At least three crossings in every straight-line drawing on six points. -/
public theorem lower : RectilinearCrossing.LowerBound 6 3 := by
  intro p hp
  have h := deletion_count RectilinearCrossingFive.lower p hp
  omega

end LeapsInBounds.Proofs.RectilinearCrossingDeletion
