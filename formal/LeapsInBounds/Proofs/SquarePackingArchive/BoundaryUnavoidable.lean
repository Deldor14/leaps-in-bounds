module

public import LeapsInBounds.Proofs.SquarePackingArchive.Unavoidable

/-!
Adapted from chelokot/square-packing-archive, BoundaryUnavoidable.lean at
`e1e9ef5de4cf419f62cd7971f7a8faaffaa7771e`. The archive credits GPT 6 Astra
with the Lean formalization; the accompanying Apache-2.0 LICENSE applies.
The strict bounds on interior coordinates are deduced directly from the frame extents.
-/

@[expose] public section

namespace SquarePackingArchive

def PlacedSquare.StrictFits (square : PlacedSquare) (side : ℝ) : Prop :=
  ∀ ⦃point⦄, square.Contains point →
    0 < point.x ∧ point.x < side ∧ 0 < point.y ∧ point.y < side

lemma PlacedSquare.StrictFits.fits
    {square : PlacedSquare} {side : ℝ} (strict : square.StrictFits side) :
    square.Fits side := by
  intro point point_mem
  obtain ⟨left, right, bottom, top⟩ := strict point_mem
  exact ⟨left.le, right.le, bottom.le, top.le⟩

lemma PlacedSquare.StrictFits.reflectY
    {square : PlacedSquare} {side : ℝ} (strict : square.StrictFits side) :
    (square.reflectY side).StrictFits side := by
  intro point point_mem
  have source_mem : square.Contains (point.reflectY side) :=
    (square.reflectY_contains_iff side (point.reflectY side)).mp (by simpa using point_mem)
  obtain ⟨left, right, bottom, top⟩ := strict source_mem
  simp only [Point.reflectY] at left right bottom top
  exact ⟨left, right, by linarith, by linarith⟩

lemma PlacedSquare.interiorContains_strict_bounds
    {square : PlacedSquare} {side : ℝ} {point : Point}
    (fits : square.Fits side) (point_mem : square.InteriorContains point) :
    0 < point.x ∧ point.x < side ∧ 0 < point.y ∧ point.y < side := by
  obtain ⟨x, y, hx, hy, rfl⟩ := point_mem
  have hc := square.center_bounds fits
  let c := square.frame.cosine
  let t := square.frame.sine
  have hpos : 0 < |c| + |t| :=
    lt_of_lt_of_le zero_lt_one square.frame.one_le_abs_cosine_add_abs_sine
  have component (a b : ℝ) (ht : |a| + |b| = |c| + |t|) :
      |x * a + y * b| < frameExtent square.frame := by
    calc
      _ ≤ |x| * |a| + |y| * |b| := by simpa [abs_mul] using abs_add_le (x*a) (y*b)
      _ ≤ max |x| |y| * |a| + max |x| |y| * |b| := by gcongr <;> simp
      _ = max |x| |y| * (|c| + |t|) := by rw [← mul_add, ht]
      _ < 1 / 2 * (|c| + |t|) := mul_lt_mul_of_pos_right (max_lt hx hy) hpos
      _ = _ := by dsimp [frameExtent, c, t]; ring
  have xbound := abs_lt.mp (component c (-t) (by simp))
  have ybound := abs_lt.mp (component t c (by rw [add_comm]))
  change 0 < square.center.x + (x*c - y*t) ∧ square.center.x + (x*c - y*t) < side ∧
    0 < square.center.y + (x*t + y*c) ∧ square.center.y + (x*t + y*c) < side
  constructor
  · linarith [hc.1, xbound.1]
  constructor
  · linarith [hc.2.1, xbound.2]
  constructor <;> linarith [hc.2.2.1, hc.2.2.2, ybound.1, ybound.2]

lemma PlacedSquare.scaleCenter_strictFits
    {square : PlacedSquare} {side factor : ℝ}
    (fits : square.Fits side) (factor_gt_one : 1 < factor) :
    (square.scaleCenter factor).StrictFits (factor * side) := by
  intro point point_mem
  have source_bounds := square.interiorContains_strict_bounds fits
    (square.interiorContains_scaled_of_scaleCenter_contains factor_gt_one point_mem)
  have factor_positive : 0 < factor := by linarith
  simp only [Point.scale, one_div_mul_eq_div] at source_bounds
  exact ⟨(div_pos_iff_of_pos_right factor_positive).mp source_bounds.1,
    by simpa [mul_comm] using (div_lt_iff₀ factor_positive).mp source_bounds.2.1,
    (div_pos_iff_of_pos_right factor_positive).mp source_bounds.2.2.1,
    by simpa [mul_comm] using (div_lt_iff₀ factor_positive).mp source_bounds.2.2.2⟩

theorem lowerBound_succ_of_strict_unavoidable
    {pointCount : ℕ} {points : Fin pointCount → Point} {side : ℝ}
    (unavoidable : ∀ square : PlacedSquare, square.StrictFits side →
      ∃ index, square.Contains (points index)) :
    IsLowerBound (pointCount + 1) side := by
  apply lowerBound_succ_of_interiorUnavoidable_below
  intro candidateSide candidate_positive candidate_lt_side
  let factor := side / candidateSide
  have factor_gt_one : 1 < factor := by
    dsimp [factor]
    exact (lt_div_iff₀ candidate_positive).2 (by simpa using candidate_lt_side)
  refine ⟨fun index => (points index).scale (1 / factor), ?_⟩
  intro square fits
  have strict : (square.scaleCenter factor).StrictFits side := by
    simpa [factor, candidate_positive.ne'] using
      square.scaleCenter_strictFits fits factor_gt_one
  obtain ⟨index, point_mem⟩ := unavoidable (square.scaleCenter factor) strict
  exact ⟨index,
    square.interiorContains_scaled_of_scaleCenter_contains factor_gt_one point_mem⟩

end SquarePackingArchive
