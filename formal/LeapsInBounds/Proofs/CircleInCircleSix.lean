module

public import LeapsInBounds.Proofs.CircleInCircleBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Closest directions and six unit disks

Graham's solution to E1921 (American Mathematical Monthly 75 (1968), 192–193)
uses the smallest angular gap between consecutive centers. We include the wrap
from the last direction to the first, so repeated directions and zero centers
require no special geometric assumptions.
-/

namespace LeapsInBounds.Proofs.CircleInCircleSix

open Real CircleInCircle CircleInCircleBasic

/-- If angular half-widths sum to at least a half turn, two circular intervals
overlap. The conclusion expresses the overlap without choosing a cut. -/
public theorem weighted_directions {k : ℕ} (a w : Fin (k+2) → ℝ)
    (ha : ∀ i, -π ≤ a i ∧ a i ≤ π) (hw : ∀ i j, w i+w j ≤ π)
    (total : π ≤ ∑ i, w i) :
    ∃ i j, i ≠ j ∧ cos (w i+w j) ≤ cos (a i-a j) := by
  let p := Tuple.sort a
  let s := a ∘ p
  let v := w ∘ p
  have sorted : Monotone s := Tuple.monotone_sort a
  by_contra! h
  have step (i : Fin (k+1)) : v i.succ + v i.castSucc < s i.succ - s i.castSucc := by
    by_contra! gap
    have hc := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr (sorted i.castSucc_le_succ))
      (show v i.succ + v i.castSucc ≤ π from hw _ _) gap
    exact (h (p i.succ) (p i.castSucc) (p.injective.ne i.castSucc_lt_succ.ne')).not_ge hc
  have interior := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (step i).le)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at interior
  let last : Fin (k+2) := Fin.last (k+1)
  have ne : (0 : Fin (k+2)) ≠ last := by
    intro e
    have := congrArg Fin.val e
    simp [last] at this
  have nonneg : 0 ≤ s 0 - s last + 2*π := by
    linarith only [show -π ≤ s 0 from (ha _).1, show s last ≤ π from (ha _).2]
  have wrap : v 0 + v last < s 0-s last+2*π := by
    by_contra! gap
    have hc := cos_le_cos_of_nonneg_of_le_pi nonneg (show v 0+v last ≤ π from hw _ _) gap
    rw [cos_add_two_pi] at hc
    exact (h (p 0) (p last) (p.injective.ne ne)).not_ge hc
  have tot : π ≤ ∑ i, v i := by
    change π ≤ ∑ i, w (p i)
    rw [Equiv.sum_comp p w]
    exact total
  change v 0 + v (Fin.last (k+1)) < s 0 - s (Fin.last (k+1)) + 2*π at wrap
  linarith only [tot, wrap, interior, Fin.sum_univ_succ v, Fin.sum_univ_castSucc v,
    Fin.sum_univ_succ s, Fin.sum_univ_castSucc s]

/-- Among at least two directions represented in a full turn, two have circular
separation at most the average gap. The cosine formulation is independent of
the choice of representatives at the endpoints. -/
public theorem close_directions {k : ℕ} (a : Fin (k+2) → ℝ)
    (lo : ∀ i, -π ≤ a i) (hi : ∀ i, a i ≤ π) :
    ∃ i j, i ≠ j ∧ cos (2 * π / ((k : ℝ) + 2)) ≤ cos (a i - a j) := by
  let δ := π / ((k : ℝ) + 2)
  have hk : 0 < (k : ℝ) + 2 := by positivity
  have full : ((k : ℝ) + 2)*δ = π := by dsimp [δ]; field_simp
  have small : δ + δ ≤ π := by
    have nonneg : 0 ≤ δ := div_nonneg pi_pos.le hk.le
    nlinarith only [full, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) nonneg]
  have total : π ≤ ∑ _ : Fin (k+2), δ := by
    simp [nsmul_eq_mul, full]
  obtain ⟨i,j,hij,gap⟩ := weighted_directions a (fun _ => δ) (fun i => ⟨lo i,hi i⟩)
    (fun _ _ => small) total
  exact ⟨i,j,hij,by simpa only [show δ + δ = 2*π/((k:ℝ)+2) by dsimp [δ]; ring] using gap⟩

/-- The squared planar norm in coordinates. -/
public theorem plane_norm_sq (p : Plane) : ‖p‖^2 = p 0^2 + p 1^2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (by positivity)

private theorem radial_bound {x y ρ g : ℝ} (ord : x ≤ y) (bound : y^2 ≤ ρ^2)
    (hg : g ≤ 1) (factor : 0 ≤ (1-2*g)*y + x) :
    x^2+y^2-2*x*y*g ≤ (2-2*g)*ρ^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ord) factor,
    mul_nonneg (show 0 ≤ 2-2*g by linarith) (sub_nonneg.mpr bound)]

private def planarComplex (p : Plane) : ℂ := ⟨p 0,p 1⟩

/-- A polar direction, with the complex argument convention at zero. -/
public noncomputable def direction (p : Plane) : ℝ := (planarComplex p).arg

public theorem direction_mem (p : Plane) : -π ≤ direction p ∧ direction p ≤ π :=
  ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

/-- Bound the squared center separation from a lower bound on the angular cosine. -/
public theorem separated_chord {n : ℕ} {R g : ℝ} {c : Fin n → Plane}
    (hc : IsPacking R c) {i j : Fin n} (hij : i ≠ j)
    (hg : g ≤ cos (direction (c i) - direction (c j))) :
    4 ≤ ‖c i‖^2 + ‖c j‖^2 - 2*‖c i‖*‖c j‖*g := by
  have nr (p : Plane) : ‖p‖ = ‖planarComplex p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [plane_norm_sq, Complex.sq_norm, Complex.normSq_apply]; dsimp [planarComplex]; ring
  have dot : ‖c i‖ * ‖c j‖ * cos (direction (c i) - direction (c j)) =
      c i 0*c j 0 + c i 1*c j 1 := by
    rw [cos_sub, nr (c i), nr (c j)]
    let z := planarComplex (c i)
    let w := planarComplex (c j)
    calc
      _ = (‖z‖*cos z.arg)*(‖w‖*cos w.arg) + (‖z‖*sin z.arg)*(‖w‖*sin w.arg) := by
        dsimp [z,w,direction]; ring
      _ = _ := by simp only [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]; rfl
  have strong := mul_nonneg (mul_nonneg (norm_nonneg (c i)) (norm_nonneg (c j))) (sub_nonneg.mpr hg)
  nlinarith only [four_le_dist_sq hc hij, plane_norm_sq (c i), plane_norm_sq (c j), strong, dot]

/-- Separation for centers in an annulus. The radial hypothesis bounds the
worst squared chord over the range of radii occurring in the packing. -/
public theorem annulus_separation {k : ℕ} {R g : ℝ} {c : Fin (k+2) → Plane}
    (hc : IsPacking R c) (hg : g ≤ 1) (hangle' : g ≤ cos (2*π/((k:ℝ)+2)))
    (factor : ∀ i j, 0 ≤ (1-2*g)*‖c j‖ + ‖c i‖) :
    4 ≤ (2-2*g)*(R-1)^2 := by
  obtain ⟨i,j,hij,hangle⟩ := close_directions (k := k) (fun t => direction (c t))
    (fun t => (direction_mem _).1) (fun t => (direction_mem _).2)
  have lower := separated_chord hc hij (hangle'.trans hangle)
  have upper (t : Fin (k+2)) : ‖c t‖^2 ≤ (R-1)^2 :=
    (plane_norm_sq _).le.trans (center_norm_sq (hc.2.1 t)).2
  rcases le_total ‖c i‖ ‖c j‖ with ord | ord
  · exact lower.trans (radial_bound ord (upper j) hg (factor i j))
  · have bound := radial_bound ord (upper i) hg (factor j i)
    linarith only [lower, bound]

/-- A squared separation inequality for packed unit disks when a closest pair
of directions has cosine at least `g`, for `g ≤ 1/2`. -/
public theorem packing_separation {k : ℕ} {R g : ℝ} {c : Fin (k+2) → Plane}
    (hc : IsPacking R c) (hg : g ≤ 1/2) (hangle' : g ≤ cos (2*π/((k:ℝ)+2))) :
    4 ≤ (2-2*g)*(R-1)^2 :=
  annulus_separation hc (by linarith) hangle' fun i j =>
    add_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)

/-- Six packed unit disks require a container of radius at least three. -/
public theorem lower_six : RadicalLowerBound 6 [(3, 1)] 1 := by
  intro R c hc
  have hR := (center_norm_sq (hc.2.1 0)).1
  have big := packing_separation (k := 4) hc (le_refl (1/2 : ℝ)) (by
    norm_num
    rw [show 2*π/6 = π/3 by ring, cos_pi_div_three])
  norm_num at big
  have order : (2 : ℝ) ≤ R-1 :=
    (sq_le_sq₀ (by norm_num) (by linarith)).mp (by linarith)
  simpa [radical] using (show (3 : ℝ) ≤ R by linarith)

end LeapsInBounds.Proofs.CircleInCircleSix
