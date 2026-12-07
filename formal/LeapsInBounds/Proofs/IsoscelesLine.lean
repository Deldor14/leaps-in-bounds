module

public import LeapsInBounds.Statements.IsoscelesSet
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Isosceles sets on the real line

The one-dimensional bound is recorded in Ionin, *Isosceles sets* (2009).
For three points in increasing order the outer distance is strictly largest.
Thus the middle point of an isosceles triple is the midpoint of the two others.
-/

namespace LeapsInBounds.Proofs.IsoscelesLine

open Finset

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private def coord (x : Line) : ℝ := x 0

private lemma dist_coord (x y : Line) : dist x y = |coord x - coord y| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]
  exact Real.dist_eq _ _

private lemma coord_injective : Function.Injective coord := by
  intro x y he
  apply dist_eq_zero.mp
  rw [dist_coord, he, sub_self, abs_zero]

/-- Every finite set of real numbers with the midpoint property has at most three elements. -/
public theorem card_le_three_of_midpoints (s : Finset ℝ)
    (mid : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → b = (a + c) / 2) : s.card ≤ 3 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let a := s.min' hs
  let c := s.max' hs
  have sub : s ⊆ {a, (a + c) / 2, c} := by
    intro b hb
    rcases (s.min'_le b hb).eq_or_lt with he | hab
    · simp [← he, a]
    rcases (s.le_max' b hb).eq_or_lt with he | hbc
    · simp [he, c]
    have hm := mid a (s.min'_mem hs) b hb c (s.max'_mem hs) hab hbc
    simp [hm]
  exact (card_le_card sub).trans card_le_three

public theorem upper : IsoscelesSet.UpperBound 1 3 := by
  classical
  intro s hs
  rw [← card_image_of_injective s coord_injective]
  apply card_le_three_of_midpoints
  intro a ha b hb c hc hab hbc
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
  have h := hs x hx y hy z hz (fun e => hab.ne (congrArg coord e))
    (fun e => (hab.trans hbc).ne (congrArg coord e)) (fun e => hbc.ne (congrArg coord e))
  simp only [dist_coord, abs_of_nonpos (sub_nonpos.mpr hab.le),
    abs_of_nonpos (sub_nonpos.mpr hbc.le), abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc).le),
    abs_of_nonneg (sub_nonneg.mpr hab.le), abs_of_nonneg (sub_nonneg.mpr hbc.le),
    abs_of_nonneg (sub_nonneg.mpr (hab.trans hbc).le)] at h
  rcases h with h | h | h <;> linarith

end LeapsInBounds.Proofs.IsoscelesLine
