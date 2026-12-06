module

public import LeapsInBounds.Proofs.CircleInCircleSix
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic

/-! Pirl's nine-disk bound. The proof uses two angular widths to account for
the possibility of two centers close to the origin. -/

namespace LeapsInBounds.Proofs.CircleInCircleNine

open Real CircleInCircle CircleInCircleBasic CircleInCircleSix

private theorem root_cap : √2 ≤ (17:ℝ)/12 := by
  apply (sq_le_sq₀ (sqrt_nonneg _) (by norm_num)).mp
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem octagon_chord : 4*sin (π/8)^2 = 2-√2 := by
  have hc := cos_two_mul (π/8)
  rw [show 2*(π/8) = π/4 by ring, cos_pi_div_four] at hc
  linarith [sin_sq_add_cos_sq (π/8)]

private theorem sine_pos : 0 < sin (π/8) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

private theorem mixed_bound {x y ρ : ℝ} (z : 0 ≤ ρ) (lo : ρ/3 ≤ x)
    (hi : x ≤ 5*ρ/12) (outer : 5*ρ/12 ≤ y) (endpt : y ≤ ρ) :
    x^2+y^2-2*x*y*(4/5) ≤ (2-√2)*ρ^2 := by
  have m₁ := mul_nonneg (sub_nonneg.mpr endpt)
    (show 0 ≤ ρ+y-(8/5)*x by linarith)
  have m₂ := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ (8/5)*ρ-x-ρ/3 by linarith)
  nlinarith only [m₁, m₂, mul_nonneg (sub_nonneg.mpr root_cap) (sq_nonneg ρ), sq_nonneg ρ]

private theorem outer_bound {x y ρ : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (xl : 5*ρ/12 ≤ x) (yl : 5*ρ/12 ≤ y) (xu : x ≤ ρ) (yu : y ≤ ρ) :
    x^2+y^2-2*x*y*(√2/2) ≤ (2-√2)*ρ^2 := by
  have ordered {u v : ℝ} (v0 : 0 ≤ v) (low : 5*ρ/12 ≤ u) (top : v ≤ ρ) (ord : u ≤ v) :
      u^2+v^2-2*u*v*(√2/2) ≤ (2-√2)*ρ^2 := by
    have factor : 0 ≤ (1-√2)*v+u := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr root_cap) v0, low, top]
    have norm := (sq_le_sq₀ v0 (v0.trans top)).mpr top
    nlinarith only [mul_nonneg (sub_nonneg.mpr ord) factor,
      mul_nonneg (show 0 ≤ 2-√2 by linarith [root_cap]) (sub_nonneg.mpr norm)]
  rcases le_total x y with ord | ord
  · exact ordered y0 xl yu ord
  · linarith only [ordered x0 yl xu ord]

/-- Pirl's exact lower bound for nine enclosed unit disks. -/
public theorem lower_nine_exact : LowerBound 9 (1+1/sin (π/8)) := by
  intro R c hc
  classical
  by_contra! small
  let ρ := R-1
  have nonneg : 0 ≤ ρ := sub_nonneg.mpr (center_norm_sq (hc.2.1 0)).1
  have reach (i : Fin 9) : ‖c i‖ ≤ ρ :=
    (sq_le_sq₀ (norm_nonneg _) nonneg).mp ((plane_norm_sq _).le.trans (center_norm_sq (hc.2.1 i)).2)
  have prod : ρ*sin (π/8) < 1 := (lt_div_iff₀ sine_pos).mp (by dsimp [ρ]; linarith)
  have limit : (2-√2)*ρ^2 < 4 := by
    rw [← octagon_chord]
    nlinarith only [(sq_lt_sq₀ (mul_nonneg nonneg sine_pos.le) zero_le_one).mpr prod]
  have size : ρ < 8/3 := by
    have hs : (3:ℝ)/8 ≤ sin (π/8) := (sq_le_sq₀ (by norm_num) sine_pos.le).mp
      (by nlinarith only [octagon_chord, root_cap])
    nlinarith only [prod, mul_nonneg nonneg (sub_nonneg.mpr hs)]
  let inner (i : Fin 9) := ‖c i‖ < 5*ρ/12
  by_cases two : ∃ a b, a ≠ b ∧ inner a ∧ inner b
  · obtain ⟨a,b,ab,ha,hb⟩ := two
    have au : ‖c a‖ < 5*ρ/12 := ha
    have bu : ‖c b‖ < 5*ρ/12 := hb
    have outer (k : Fin 9) (ka : k ≠ a) (kb : k ≠ b) : 5*ρ/12 ≤ ‖c k‖ := by
      by_contra! ku
      have bound {t : Fin 9} (h : ‖c t‖ < 5*ρ/12) : c t 0^2+c t 1^2 ≤ (10/9:ℝ)^2 := by
        rw [← plane_norm_sq]
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (by linarith)
      nlinarith only [bound au, bound bu, bound ku, four_le_dist_sq hc ab,
        four_le_dist_sq hc ka, four_le_dist_sq hc kb, sq_nonneg (c a 0+c b 0+c k 0),
        sq_nonneg (c a 1+c b 1+c k 1)]
    have low (i : Fin 9) : ρ/3 ≤ ‖c i‖ := by
      have low' {j : Fin 9} (hij : i ≠ j) (uj : ‖c j‖ < 5*ρ/12) : ρ/3 ≤ ‖c i‖ := by
        have sep := (disjoint_ball_ball_iff one_pos one_pos).mp (hc.2.2 i j hij)
        have tr := dist_triangle_right (c i) (c j) 0
        simp only [dist_zero_right] at tr
        linarith
      by_cases ia : i = a
      · exact low' (ia ▸ ab) bu
      · exact low' ia au
    let inside (i : Fin 9) := i=a ∨ i=b
    let w (i : Fin 9) := if inside i then π/16 else π/8
    have wt (i : Fin 9) : w i = π/8 - (if i=a then π/16 else 0) - (if i=b then π/16 else 0) := by
      by_cases ia : i=a <;> by_cases ib : i=b <;> simp_all [w,inside] <;> ring
    have total : π ≤ ∑ i, w i := by
      simp only [wt, Finset.sum_sub_distrib]
      simp
      linarith
    have bound_w (i : Fin 9) : w i ≤ π/8 := by
      dsimp [w]; split <;> linarith [pi_pos]
    obtain ⟨i,j,hij,gap⟩ := weighted_directions (k := 7) (fun k => direction (c k)) w
      (fun _ => direction_mem _) (fun i j => by linarith [bound_w i, bound_w j, pi_pos]) total
    have near {k} (ink : inside k) : ‖c k‖ ≤ 5*ρ/12 := by
      rcases ink with rfl | rfl
      · exact au.le
      · exact bu.le
    have far {k} (out : ¬ inside k) : 5*ρ/12 ≤ ‖c k‖ :=
      outer k (fun h => out (Or.inl h)) (fun h => out (Or.inr h))
    have mix : (4:ℝ)/5 ≤ cos (π/16+π/8) := by
      have root : (11:ℝ)/5 ≤ √5 := by
        apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
        rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]; norm_num
      have cmp := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/16+π/8)
        (by linarith [pi_pos] : π/5 ≤ π) (by linarith [pi_pos] : π/16+π/8 ≤ π/5)
      rw [cos_pi_div_five] at cmp
      linarith
    by_cases ii : inside i <;> by_cases jj : inside j
    · simp only [w, ite_eq_left ii, ite_eq_left jj] at gap
      have pos := cos_nonneg_of_mem_Icc (x := π/16+π/16) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
      have chord := separated_chord hc hij (pos.trans gap)
      have cap {k} (ink : inside k) := (sq_le_sq₀ (norm_nonneg (c k)) (by positivity : 0 ≤ 5*ρ/12)).mpr (near ink)
      nlinarith only [chord, cap ii, cap jj, limit, sq_nonneg ρ,
        mul_nonneg (sub_nonneg.mpr root_cap) (sq_nonneg ρ)]
    · simp only [w, ite_eq_left ii, ite_eq_right jj] at gap
      linarith only [separated_chord hc hij (mix.trans gap),
        mixed_bound nonneg (low i) (near ii) (far jj) (reach j), limit]
    · simp only [w, ite_eq_right ii, ite_eq_left jj] at gap
      rw [add_comm (π/8) (π/16)] at gap
      linarith only [separated_chord hc hij (mix.trans gap),
        mixed_bound nonneg (low j) (near jj) (far ii) (reach i), limit]
    · simp only [w, ite_eq_right ii, ite_eq_right jj] at gap
      rw [show π/8+π/8=π/4 by ring, cos_pi_div_four] at gap
      linarith only [separated_chord hc hij gap, limit,
        outer_bound (norm_nonneg _) (norm_nonneg _) (far ii) (far jj) (reach i) (reach j)]
  · have except : ∃ t, ∀ j, j ≠ t → 5*ρ/12 ≤ ‖c j‖ := by
      by_cases one : ∃ i, inner i
      · obtain ⟨t,ht⟩ := one
        exact ⟨t,fun j ne => le_of_not_gt (fun h => two ⟨t,j,ne.symm,ht,h⟩)⟩
      · exact ⟨0,fun j _ => le_of_not_gt (fun h => one ⟨j,h⟩)⟩
    obtain ⟨t,outer⟩ := except
    let d (i : Fin 8) := c (t.succAbove i)
    have packed : IsPacking R d := ⟨hc.1,fun i => hc.2.1 _,fun i j hij =>
      hc.2.2 _ _ ((Fin.succAbove_right_injective (p := t)).ne hij)⟩
    have factor (i j : Fin 8) : 0 ≤ (1-2*(√2/2))*‖d j‖ + ‖d i‖ := by
      have lo : 5*ρ/12 ≤ ‖d i‖ := outer _ (Fin.succAbove_ne _ _)
      have hi : ‖d j‖ ≤ ρ := reach _
      nlinarith only [lo, hi, mul_nonneg (sub_nonneg.mpr root_cap) (norm_nonneg (d j))]
    have h := annulus_separation (k := 6) packed (show √2/2 ≤ 1 by linarith [root_cap])
      (by norm_num; rw [show 2*π/8=π/4 by ring, cos_pi_div_four]) factor
    change 4 ≤ (2-2*(√2/2))*ρ^2 at h
    linarith only [h, limit]

/-- Certified downward rounding to twelve decimal places. -/
public theorem lower_nine : RadicalLowerBound 9 [(451640741219, 1)] 125000000000 := by
  intro R c hc
  have exactBound := lower_nine_exact R c hc
  have root : (14142135623730950:ℝ)/10000000000000000 ≤ √2 := by
    apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have scale : (326640741219/125000000000 : ℝ)*sin (π/8) ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) sine_pos.le) zero_le_one).mp
    nlinarith only [root, octagon_chord]
  have frac := (le_div_iff₀ sine_pos).mpr scale
  norm_num [radical]
  linarith

end LeapsInBounds.Proofs.CircleInCircleNine
