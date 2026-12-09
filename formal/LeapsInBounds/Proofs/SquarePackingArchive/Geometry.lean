module

public import LeapsInBounds.Proofs.SquarePackingArchive.Center

/-!
Adapted from chelokot/square-packing-archive, file Geometry.lean at
`e1e9ef5de4cf419f62cd7971f7a8faaffaa7771e`. This extract keeps the
lemmas used for the seven-point obstruction. The archive credits GPT 6 Astra
with the Lean formalization. Distributed under the accompanying Apache-2.0 LICENSE.
-/

@[expose] public section

namespace SquarePackingArchive

def Point.translate (horizontal vertical : ℝ) (point : Point) : Point :=
  ⟨point.x + horizontal, point.y + vertical⟩

def Point.swap (point : Point) : Point :=
  ⟨point.y, point.x⟩

def Point.reflectX (coordinateSum : ℝ) (point : Point) : Point :=
  ⟨coordinateSum - point.x, point.y⟩

def Point.reflectY (coordinateSum : ℝ) (point : Point) : Point :=
  ⟨point.x, coordinateSum - point.y⟩

@[simp] lemma Point.swap_swap (point : Point) :
    point.swap.swap = point := by
  rfl

lemma Point.swap_injective : Function.Injective Point.swap := by
  intro left right equality
  have := congrArg Point.swap equality
  simpa using this

@[simp] lemma Point.reflectX_reflectX (coordinateSum : ℝ) (point : Point) :
    (point.reflectX coordinateSum).reflectX coordinateSum = point := by
  cases point
  simp [Point.reflectX]

lemma Point.reflectX_injective (coordinateSum : ℝ) :
    Function.Injective (Point.reflectX coordinateSum) := by
  intro left right equality
  have := congrArg (Point.reflectX coordinateSum) equality
  simpa using this

@[simp] lemma Point.reflectY_reflectY (coordinateSum : ℝ) (point : Point) :
    (point.reflectY coordinateSum).reflectY coordinateSum = point := by
  cases point
  simp [Point.reflectY]

lemma Point.reflectY_injective (coordinateSum : ℝ) :
    Function.Injective (Point.reflectY coordinateSum) := by
  intro left right equality
  have := congrArg (Point.reflectY coordinateSum) equality
  simpa using this

lemma Frame.cosine_le_one (frame : Frame) (cosine_nonnegative : 0 ≤ frame.cosine) :
    frame.cosine ≤ 1 := by
  nlinarith [frame.unit, sq_nonneg frame.sine]

lemma Frame.sine_le_one (frame : Frame) (sine_nonnegative : 0 ≤ frame.sine) :
    frame.sine ≤ 1 := by
  nlinarith [frame.unit, sq_nonneg frame.cosine]

def Frame.swap (frame : Frame) : Frame where
  cosine := frame.sine
  sine := frame.cosine
  unit := by nlinarith [frame.unit]

def Frame.rotateQuarter (frame : Frame) : Frame where
  cosine := -frame.sine
  sine := frame.cosine
  unit := by nlinarith [frame.unit]

def Frame.reflectX (frame : Frame) : Frame where
  cosine := -frame.cosine
  sine := frame.sine
  unit := by nlinarith [frame.unit]

def Frame.reflectY (frame : Frame) : Frame where
  cosine := frame.cosine
  sine := -frame.sine
  unit := by nlinarith [frame.unit]

def PlacedSquare.translate
    (horizontal vertical : ℝ) (square : PlacedSquare) : PlacedSquare where
  center := square.center.translate horizontal vertical
  frame := square.frame

def PlacedSquare.swap (square : PlacedSquare) : PlacedSquare where
  center := square.center.swap
  frame := square.frame.swap

def PlacedSquare.rotateQuarter (square : PlacedSquare) : PlacedSquare where
  center := square.center
  frame := square.frame.rotateQuarter

def PlacedSquare.rotateHalf (square : PlacedSquare) : PlacedSquare :=
  square.rotateQuarter.rotateQuarter

def PlacedSquare.rotateThreeQuarter (square : PlacedSquare) : PlacedSquare :=
  square.rotateHalf.rotateQuarter

def PlacedSquare.reflectX (coordinateSum : ℝ) (square : PlacedSquare) : PlacedSquare where
  center := square.center.reflectX coordinateSum
  frame := square.frame.reflectX

def PlacedSquare.reflectY (coordinateSum : ℝ) (square : PlacedSquare) : PlacedSquare where
  center := square.center.reflectY coordinateSum
  frame := square.frame.reflectY

noncomputable def PlacedSquare.firstQuadrant (square : PlacedSquare) : PlacedSquare :=
  if 0 ≤ square.frame.cosine then
    if 0 ≤ square.frame.sine then square else square.rotateQuarter
  else if 0 ≤ square.frame.sine then square.rotateThreeQuarter else square.rotateHalf

lemma PlacedSquare.firstQuadrant_cosine_nonnegative (square : PlacedSquare) :
    0 ≤ square.firstQuadrant.frame.cosine := by
  simp only [PlacedSquare.firstQuadrant]
  split_ifs with cosine_nonnegative sine_nonnegative sine_nonnegative
  · exact cosine_nonnegative
  · simp [PlacedSquare.rotateQuarter, Frame.rotateQuarter]
    linarith
  · simp [PlacedSquare.rotateThreeQuarter, PlacedSquare.rotateHalf,
      PlacedSquare.rotateQuarter, Frame.rotateQuarter]
    exact sine_nonnegative
  · simp [PlacedSquare.rotateHalf, PlacedSquare.rotateQuarter, Frame.rotateQuarter]
    linarith

lemma PlacedSquare.firstQuadrant_sine_nonnegative (square : PlacedSquare) :
    0 ≤ square.firstQuadrant.frame.sine := by
  simp only [PlacedSquare.firstQuadrant]
  split_ifs with cosine_nonnegative sine_nonnegative sine_nonnegative
  · exact sine_nonnegative
  · simp [PlacedSquare.rotateQuarter, Frame.rotateQuarter]
    exact cosine_nonnegative
  · simp [PlacedSquare.rotateThreeQuarter, PlacedSquare.rotateHalf,
      PlacedSquare.rotateQuarter, Frame.rotateQuarter]
    linarith
  · simp [PlacedSquare.rotateHalf, PlacedSquare.rotateQuarter, Frame.rotateQuarter]
    linarith

@[simp] lemma PlacedSquare.firstQuadrant_center (square : PlacedSquare) :
    square.firstQuadrant.center = square.center := by
  simp only [PlacedSquare.firstQuadrant]
  split_ifs <;>
    rfl

def PlacedSquare.localX (square : PlacedSquare) (point : Point) : ℝ :=
  (point.x - square.center.x) * square.frame.cosine +
    (point.y - square.center.y) * square.frame.sine

def PlacedSquare.localY (square : PlacedSquare) (point : Point) : ℝ :=
  -(point.x - square.center.x) * square.frame.sine +
    (point.y - square.center.y) * square.frame.cosine

lemma PlacedSquare.contains_iff_localCoordinates
    (square : PlacedSquare) (point : Point) :
    square.Contains point ↔
      |square.localX point| ≤ 1 / 2 ∧
        |square.localY point| ≤ 1 / 2 := by
  constructor
  · rintro ⟨localX, localY, localX_le, localY_le, rfl⟩
    have recovered_localX :
        square.localX (square.point localX localY) = localX := by
      dsimp [PlacedSquare.localX, PlacedSquare.point, Frame.place]
      linear_combination localX * square.frame.unit
    have recovered_localY :
        square.localY (square.point localX localY) = localY := by
      dsimp [PlacedSquare.localY, PlacedSquare.point, Frame.place]
      linear_combination localY * square.frame.unit
    rw [recovered_localX, recovered_localY]
    exact ⟨localX_le, localY_le⟩
  · rintro ⟨localX_le, localY_le⟩
    refine ⟨square.localX point, square.localY point,
      localX_le, localY_le, ?_⟩
    rw [Point.mk.injEq]
    constructor
    · dsimp [PlacedSquare.localX, PlacedSquare.localY,
        PlacedSquare.point, Frame.place]
      linear_combination
        -(point.x - square.center.x) * square.frame.unit
    · dsimp [PlacedSquare.localX, PlacedSquare.localY,
        PlacedSquare.point, Frame.place]
      linear_combination
        -(point.y - square.center.y) * square.frame.unit

@[simp] lemma PlacedSquare.translate_contains_iff
    (square : PlacedSquare) (horizontal vertical : ℝ) (point : Point) :
    (square.translate horizontal vertical).Contains
        (point.translate horizontal vertical) ↔
      square.Contains point := by
  rw [(square.translate horizontal vertical).contains_iff_localCoordinates,
    square.contains_iff_localCoordinates]
  constructor <;> intro coordinates <;> convert coordinates using 1 <;>
    simp [PlacedSquare.translate, Point.translate, PlacedSquare.localX,
      PlacedSquare.localY]

@[simp] lemma PlacedSquare.swap_contains_iff
    (square : PlacedSquare) (point : Point) :
    square.swap.Contains point.swap ↔ square.Contains point := by
  constructor
  · rintro ⟨localX, localY, localX_le, localY_le, point_eq⟩
    refine ⟨localX, -localY, localX_le, by simpa using localY_le, ?_⟩
    apply Point.swap_injective
    rw [point_eq, Point.mk.injEq]
    constructor
    · simp [PlacedSquare.swap, PlacedSquare.point, Frame.swap,
        Frame.place, Point.swap]
      ring
    · simp [PlacedSquare.swap, PlacedSquare.point, Frame.swap,
        Frame.place, Point.swap]
  · rintro ⟨localX, localY, localX_le, localY_le, point_eq⟩
    refine ⟨localX, -localY, localX_le, by simpa using localY_le, ?_⟩
    rw [point_eq, Point.mk.injEq]
    constructor
    · simp [PlacedSquare.swap, PlacedSquare.point, Frame.swap,
        Frame.place, Point.swap]
    · simp [PlacedSquare.swap, PlacedSquare.point, Frame.swap,
        Frame.place, Point.swap]
      ring

@[simp] lemma PlacedSquare.reflectX_contains_iff
    (square : PlacedSquare) (coordinateSum : ℝ) (point : Point) :
    (square.reflectX coordinateSum).Contains (point.reflectX coordinateSum) ↔
      square.Contains point := by
  constructor
  · rintro ⟨localX, localY, localX_le, localY_le, point_eq⟩
    refine ⟨localX, -localY, localX_le, by simpa using localY_le, ?_⟩
    apply Point.reflectX_injective coordinateSum
    rw [point_eq, Point.mk.injEq]
    constructor
    · simp [PlacedSquare.reflectX, PlacedSquare.point,
        Frame.reflectX, Frame.place, Point.reflectX]
      ring
    · simp [PlacedSquare.reflectX, PlacedSquare.point,
        Frame.reflectX, Frame.place, Point.reflectX]
  · rintro ⟨localX, localY, localX_le, localY_le, point_eq⟩
    refine ⟨localX, -localY, localX_le, by simpa using localY_le, ?_⟩
    rw [point_eq, Point.mk.injEq]
    constructor
    · simp [PlacedSquare.reflectX, PlacedSquare.point,
        Frame.reflectX, Frame.place, Point.reflectX]
      ring
    · simp [PlacedSquare.reflectX, PlacedSquare.point,
        Frame.reflectX, Frame.place, Point.reflectX]

@[simp] lemma PlacedSquare.reflectY_contains_iff
    (square : PlacedSquare) (coordinateSum : ℝ) (point : Point) :
    (square.reflectY coordinateSum).Contains (point.reflectY coordinateSum) ↔
      square.Contains point := by
  constructor
  · rintro ⟨localX, localY, localX_le, localY_le, point_eq⟩
    refine ⟨localX, -localY, localX_le, by simpa using localY_le, ?_⟩
    apply Point.reflectY_injective coordinateSum
    rw [point_eq, Point.mk.injEq]
    constructor
    · simp [PlacedSquare.reflectY, PlacedSquare.point,
        Frame.reflectY, Frame.place, Point.reflectY]
    · simp [PlacedSquare.reflectY, PlacedSquare.point,
        Frame.reflectY, Frame.place, Point.reflectY]
      ring
  · rintro ⟨localX, localY, localX_le, localY_le, point_eq⟩
    refine ⟨localX, -localY, localX_le, by simpa using localY_le, ?_⟩
    rw [point_eq, Point.mk.injEq]
    constructor
    · simp [PlacedSquare.reflectY, PlacedSquare.point,
        Frame.reflectY, Frame.place, Point.reflectY]
    · simp [PlacedSquare.reflectY, PlacedSquare.point,
        Frame.reflectY, Frame.place, Point.reflectY]
      ring

@[simp] lemma PlacedSquare.rotateQuarter_contains_iff
    (square : PlacedSquare) (point : Point) :
    square.rotateQuarter.Contains point ↔ square.Contains point := by
  constructor
  · rintro ⟨localX, localY, localX_le, localY_le, point_eq⟩
    refine ⟨-localY, localX, ?_, ?_, ?_⟩
    · simpa using localY_le
    · simpa using localX_le
    · rw [point_eq, Point.mk.injEq]
      constructor <;>
        simp [PlacedSquare.rotateQuarter, PlacedSquare.point,
          Frame.rotateQuarter, Frame.place] <;>
        ring
  · rintro ⟨localX, localY, localX_le, localY_le, point_eq⟩
    refine ⟨localY, -localX, ?_, ?_, ?_⟩
    · simpa using localY_le
    · simpa using localX_le
    · rw [point_eq, Point.mk.injEq]
      constructor <;>
        simp [PlacedSquare.rotateQuarter, PlacedSquare.point,
          Frame.rotateQuarter, Frame.place] <;>
        ring

@[simp] lemma PlacedSquare.firstQuadrant_contains_iff
    (square : PlacedSquare) (point : Point) :
    square.firstQuadrant.Contains point ↔ square.Contains point := by
  simp only [PlacedSquare.firstQuadrant]
  split_ifs <;>
    simp [PlacedSquare.rotateHalf, PlacedSquare.rotateThreeQuarter]

@[simp] lemma Container.swap_contains_iff (side : ℝ) (point : Point) :
    Container.Contains side point.swap ↔ Container.Contains side point := by
  simp only [Container.Contains, Point.swap]
  tauto

@[simp] lemma Container.reflectX_contains_iff (side : ℝ) (point : Point) :
    Container.Contains side (point.reflectX side) ↔
      Container.Contains side point := by
  simp only [Container.Contains, Point.reflectX]
  constructor <;> rintro ⟨left, right, bottom, top⟩ <;>
    exact ⟨by linarith, by linarith, bottom, top⟩

@[simp] lemma Container.reflectY_contains_iff (side : ℝ) (point : Point) :
    Container.Contains side (point.reflectY side) ↔
      Container.Contains side point := by
  simp only [Container.Contains, Point.reflectY]
  constructor <;> rintro ⟨left, right, bottom, top⟩ <;>
    exact ⟨left, right, by linarith, by linarith⟩

@[simp] lemma PlacedSquare.swap_fits_iff
    (square : PlacedSquare) (side : ℝ) :
    square.swap.Fits side ↔ square.Fits side := by
  constructor
  · intro fits point point_mem
    have swapped_bounds := fits
      ((square.swap_contains_iff point).2 point_mem)
    exact (Container.swap_contains_iff side point).1 swapped_bounds
  · intro fits point point_mem
    have source_mem := (square.swap_contains_iff point.swap).1 (by
      simpa using point_mem)
    have source_bounds := fits source_mem
    exact (Container.swap_contains_iff side point).1 source_bounds

@[simp] lemma PlacedSquare.reflectX_fits_iff
    (square : PlacedSquare) (side : ℝ) :
    (square.reflectX side).Fits side ↔ square.Fits side := by
  constructor
  · intro fits point point_mem
    have reflected_bounds := fits
      ((square.reflectX_contains_iff side point).2 point_mem)
    exact (Container.reflectX_contains_iff side point).1 reflected_bounds
  · intro fits point point_mem
    have source_mem := (square.reflectX_contains_iff side
      (point.reflectX side)).1 (by simpa using point_mem)
    have source_bounds := fits source_mem
    exact (Container.reflectX_contains_iff side point).1 source_bounds

@[simp] lemma PlacedSquare.reflectY_fits_iff
    (square : PlacedSquare) (side : ℝ) :
    (square.reflectY side).Fits side ↔ square.Fits side := by
  constructor
  · intro fits point point_mem
    have reflected_bounds := fits
      ((square.reflectY_contains_iff side point).2 point_mem)
    exact (Container.reflectY_contains_iff side point).1 reflected_bounds
  · intro fits point point_mem
    have source_mem := (square.reflectY_contains_iff side
      (point.reflectY side)).1 (by simpa using point_mem)
    have source_bounds := fits source_mem
    exact (Container.reflectY_contains_iff side point).1 source_bounds

@[simp] lemma PlacedSquare.firstQuadrant_fits_iff
    (square : PlacedSquare) (side : ℝ) :
    square.firstQuadrant.Fits side ↔ square.Fits side := by
  constructor
  · intro fits point point_mem
    exact fits ((square.firstQuadrant_contains_iff point).2 point_mem)
  · intro fits point point_mem
    exact fits ((square.firstQuadrant_contains_iff point).1 point_mem)

lemma PlacedSquare.InteriorDisjoint.symm
    {left right : PlacedSquare} (disjoint : left.InteriorDisjoint right) :
    right.InteriorDisjoint left := by
  intro point shared
  exact disjoint point ⟨shared.2, shared.1⟩

def dot (leftX leftY rightX rightY : ℝ) : ℝ :=
  leftX * rightX + leftY * rightY

noncomputable def PlacedSquare.projectionRadius
    (square : PlacedSquare) (axisX axisY : ℝ) : ℝ :=
  (|dot axisX axisY square.frame.cosine square.frame.sine| +
    |dot axisX axisY (-square.frame.sine) square.frame.cosine|) / 2

def PlacedSquare.SeparatedOn
    (left right : PlacedSquare) (axisX axisY : ℝ) : Prop :=
  left.projectionRadius axisX axisY + right.projectionRadius axisX axisY ≤
    |dot
      (right.center.x - left.center.x)
      (right.center.y - left.center.y)
      axisX axisY|

end SquarePackingArchive
