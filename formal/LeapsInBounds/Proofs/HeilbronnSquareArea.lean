module

public import LeapsInBounds.Statements.Heilbronn
import Mathlib.Tactic

/-!
# Triangles in the unit square

The elementary upper bound is recorded by Leaps in Bounds via M. Goldberg,
*Maximizing the smallest triangle made by N points in a square* (1972).
-/

namespace LeapsInBounds.Proofs.HeilbronnSquareArea

open Heilbronn

/-- With the vertices ordered horizontally, twice the signed area is a difference
of two numbers in the interval from zero to the horizontal span. -/
private theorem ordered {p q r : Plane} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (hr : r ∈ unitSquare) (hpq : p 0 ≤ q 0) (hqr : q 0 ≤ r 0) :
    area p q r ≤ 1 / 2 := by
  obtain ⟨px, _, py, py'⟩ := hp
  obtain ⟨_, _, qy, qy'⟩ := hq
  obtain ⟨_, rx, ry, ry'⟩ := hr
  have pq := sub_nonneg.mpr hpq
  have qr := sub_nonneg.mpr hqr
  have pr := sub_nonneg.mpr (hpq.trans hqr)
  unfold area
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply abs_le.mpr
  constructor
  · nlinarith only [px, rx, mul_nonneg pq ry, mul_nonneg qr py,
      mul_nonneg pr (sub_nonneg.mpr qy')]
  · nlinarith only [px, rx, mul_nonneg pq (sub_nonneg.mpr ry'),
      mul_nonneg qr (sub_nonneg.mpr py'), mul_nonneg pr qy]

private theorem cycle (p q r : Plane) : area p q r = area q r p := by
  unfold area
  congr 2
  ring

private theorem reverse (p q r : Plane) : area p q r = area r q p := by
  unfold area
  rw [← abs_neg ((q 0 - r 0) * (p 1 - r 1) - (p 0 - r 0) * (q 1 - r 1))]
  congr 2
  ring

/-- Every triangle in the unit square has area at most one half. -/
public theorem area_le_half {p q r : Plane} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (hr : r ∈ unitSquare) : area p q r ≤ 1 / 2 := by
  rcases le_total (p 0) (q 0) with hpq | hqp
  · rcases le_total (q 0) (r 0) with hqr | hrq
    · exact ordered hp hq hr hpq hqr
    · rcases le_total (r 0) (p 0) with hrp | hpr
      · rw [← cycle r p q]
        exact ordered hr hp hq hrp hpq
      · rw [cycle, reverse]
        exact ordered hp hr hq hpr hrq
  · rcases le_total (p 0) (r 0) with hpr | hrp
    · rw [reverse, cycle]
      exact ordered hq hp hr hqp hpr
    · rcases le_total (q 0) (r 0) with hqr | hrq
      · rw [cycle]
        exact ordered hq hr hp hqr hrp
      · rw [reverse]
        exact ordered hr hq hp hrq hqp

/-- Any placement of at least three points supplies a triangle to which the area bound applies. -/
public theorem square_upper {n : ℕ} (hn : 3 ≤ n) : UpperBound unitSquare n (1 / 2) := by
  intro b x hx
  let e := Fin.castLEEmb hn
  exact (hx.2 (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide))).trans (area_le_half (hx.1 _) (hx.1 _) (hx.1 _))

public theorem upper : SquareRadicalUpperBound 3 [(1, 1)] 2 := by
  simpa [SquareRadicalUpperBound, radical] using square_upper (n := 3) (by decide)

end LeapsInBounds.Proofs.HeilbronnSquareArea
