module

public import LeapsInBounds.Statements.SquarePacking
public import LeapsInBounds.Proofs.SquarePackingArchive.Center
import Mathlib.Tactic

/-!
# Transfer from affine isometries to center-and-frame square packings

The archive of chelokot (whose attribution credits GPT 6 Astra with the Lean
formalization) represents a square by its center and a positively oriented
orthonormal frame. Leaps permits both orientations of an affine isometry.
Reflecting the local second coordinate preserves the centered unit square.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.SquarePackingCenter

open SquarePacking SquarePackingArchive
open scoped RealInnerProductSpace

private abbrev vec (x y : ℝ) : Plane := !₂[x, y]
private noncomputable abbrev originCenter := vec (1 / 2) (1 / 2)
private abbrev world (z : Point) := vec z.x z.y

private theorem dot_coords (u v : Plane) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- The second column of an orthogonal matrix is the quarter turn of its
first column, up to reversing its sign. -/
private theorem columns (L : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ (F : Frame) (sign : ℝ), |sign| = 1 ∧
      L (vec 1 0) = vec F.cosine F.sine ∧
      L (vec 0 1) = vec (-sign * F.sine) (sign * F.cosine) := by
  let u := L (vec 1 0)
  let v := L (vec 0 1)
  have hu0 := L.inner_map_map (vec 1 0) (vec 1 0)
  have hv0 := L.inner_map_map (vec 0 1) (vec 0 1)
  have huv0 := L.inner_map_map (vec 1 0) (vec 0 1)
  rw [dot_coords, dot_coords] at hu0 hv0 huv0
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by simpa [u, sq] using hu0
  have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := by simpa [v, sq] using hv0
  have huv : u 0 * v 0 + u 1 * v 1 = 0 := by simpa [u, v] using huv0
  let sign := u 0 * v 1 - u 1 * v 0
  have hs : sign ^ 2 = 1 := by
    dsimp [sign]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu + hv -
      (u 0 * v 0 + u 1 * v 1) * huv
  refine ⟨⟨u 0, u 1, hu⟩, sign, ?_, ?_, ?_⟩
  · nlinarith [sq_abs sign, abs_nonneg sign]
  · ext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i
    · change v 0 = -sign * u 1
      dsimp [sign]
      linear_combination -(v 0) * hu + (u 0) * huv
    · change v 1 = sign * u 0
      dsimp [sign]
      linear_combination -(v 1) * hu + (u 1) * huv

private theorem interior_square (x y : ℝ) (hx : |x| < 1 / 2) (hy : |y| < 1 / 2) :
    vec (x + 1 / 2) (y + 1 / 2) ∈ interior (square 1) := by
  let U : Set Plane := ((fun p : Plane => p 0) ⁻¹' Set.Ioo 0 1) ∩
    ((fun p : Plane => p 1) ⁻¹' Set.Ioo 0 1)
  have hopen : IsOpen U := by
    exact (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hsub : U ⊆ square 1 := by
    intro p hp i
    fin_cases i
    · exact ⟨hp.1.1.le, hp.1.2.le⟩
    · exact ⟨hp.2.1.le, hp.2.2.le⟩
  apply interior_maximal hsub hopen
  rcases abs_lt.mp hx with ⟨h₁, h₂⟩
  rcases abs_lt.mp hy with ⟨h₃, h₄⟩
  change (0 < x + 1/2 ∧ x + 1/2 < 1) ∧ (0 < y + 1/2 ∧ y + 1/2 < 1)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem placement (f : Plane ≃ᵃⁱ[ℝ] Plane) :
    ∃ p : PlacedSquare,
      (∀ z, p.Contains z → world z ∈ f '' square 1) ∧
      (∀ z, p.InteriorContains z → world z ∈ interior (f '' square 1)) := by
  obtain ⟨F, sign, hsign, h₀, h₁⟩ := columns f.linearIsometryEquiv
  let c := f originCenter
  let p : PlacedSquare := ⟨⟨c 0, c 1⟩, F⟩
  have hsq : sign ^ 2 = 1 := by rw [← sq_abs, hsign]; norm_num
  have point (x y : ℝ) :
      f (vec (x + 1/2) (sign * y + 1/2)) = world (p.point x y) := by
    have ha : vec (x + 1/2) (sign * y + 1/2) =
        (x • vec 1 0 + (sign * y) • vec 0 1) +ᵥ originCenter := by
      ext i
      fin_cases i <;> simp [vec, originCenter, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply]
    rw [ha, f.map_vadd, map_add, map_smul, map_smul, h₀, h₁]
    ext i
    fin_cases i <;>
      simp [p, c, vec, PlacedSquare.point, Frame.place, vadd_eq_add,
        PiLp.add_apply, PiLp.smul_apply]
    · linear_combination -(y * F.sine) * hsq
    · linear_combination (y * F.cosine) * hsq
  refine ⟨p, ?_, ?_⟩
  · rintro z ⟨x, y, hx, hy, rfl⟩
    refine ⟨_, ?_, point x y⟩
    have hy' : |sign * y| ≤ 1 / 2 := by rwa [abs_mul, hsign, one_mul]
    rcases abs_le.mp hx with ⟨a, b⟩
    rcases abs_le.mp hy' with ⟨h, k⟩
    intro i
    fin_cases i
    · change 0 ≤ x + 1/2 ∧ x + 1/2 ≤ 1
      constructor <;> linarith
    · change 0 ≤ sign*y + 1/2 ∧ sign*y + 1/2 ≤ 1
      constructor <;> linarith
  · rintro z ⟨x, y, hx, hy, rfl⟩
    change world (p.point x y) ∈ interior (f.toHomeomorph '' square 1)
    rw [← f.toHomeomorph.image_interior]
    refine ⟨_, interior_square x (sign * y) hx ?_, point x y⟩
    rwa [abs_mul, hsign, one_mul]

/-- Every packing by affine isometries supplies a packing in the frame
representation, with the same side and number of squares. -/
theorem has_frame_packing {n : ℕ} {s : ℝ} {f : Fin n → Plane ≃ᵃⁱ[ℝ] Plane}
    (h : IsPacking s f) : HasPacking n s := by
  classical
  choose p hclosed hopen using fun i => placement (f i)
  refine ⟨⟨p, h.1, ?_, ?_⟩⟩
  · intro i z hz
    have hmem := h.2.1 i (hclosed i z hz)
    exact ⟨(hmem 0).1, (hmem 0).2, (hmem 1).1, (hmem 1).2⟩
  · intro i j hij z hz
    exact Set.disjoint_left.mp (h.2.2 i j hij) (hopen i z hz.1) (hopen j z hz.2)

/-- A lower bound in the archive's model is also a lower bound for Leaps. -/
theorem of_frame_lower {n : ℕ} {b : ℝ} (h : IsLowerBound n b) : LowerBound n b :=
  fun _ _ hp => h _ (has_frame_packing hp)

theorem lower_two : SqrtLowerBound 2 4 := by
  change LowerBound 2 (Real.sqrt 4)
  rw [show Real.sqrt 4 = 2 by norm_num]
  exact of_frame_lower fun _ ⟨p⟩ => Records.NearSquare.two_squares_side_ge_two p

/-- Discarding squares preserves a packing and hence transfers lower bounds
to every larger square count. -/
theorem lower_of_le_count {n m k : ℕ} (hnm : n ≤ m) (lower : SqrtLowerBound n k) :
    SqrtLowerBound m k := by
  intro s f h
  let e := Fin.castLEEmb hnm
  exact lower s (f ∘ e)
    ⟨h.1, fun i => h.2.1 (e i), fun i j hij => h.2.2 (e i) (e j) (e.injective.ne hij)⟩

theorem lower_three : SqrtLowerBound 3 4 := by
  exact lower_of_le_count (by decide : 2 ≤ 3) lower_two

end LeapsInBounds.Proofs.SquarePackingCenter
