module

public import LeapsInBounds.Proofs.CircleInSquareEight.Geometry
import Mathlib.Tactic

/-! # The rotated central square cannot accommodate four separated centers -/

@[expose] public section
namespace LeapsInBounds.Proofs.CircleInSquareEight

open CircleInSquare

private theorem four_centers {L : ℝ} (hL : 0 ≤ L) (x y : Fin 4 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ L)
    (hs : ∀ i j, i ≠ j → 4 ≤ (x i - x j)^2 + (y i - y j)^2) : 2 ≤ L := by
  let c (i : Fin 4) : Plane := !₂[1 + x i, 1 + y i]
  have cx (i : Fin 4) : c i 0 = 1 + x i := rfl
  have cy (i : Fin 4) : c i 1 = 1 + y i := rfl
  have pack : IsPacking (L+2) c := by
    refine ⟨by linarith,?_,?_⟩
    · intro i z hz
      have small := Metric.mem_closedBall.mp hz
      have a := (PiLp.dist_apply_le z (c i) 0).trans small
      have b := (PiLp.dist_apply_le z (c i) 1).trans small
      rw [Real.dist_eq,abs_le,cx] at a
      rw [Real.dist_eq,abs_le,cy] at b
      exact ⟨by linarith [(hx i).1],by linarith [(hx i).2],
             by linarith [(hy i).1],by linarith [(hy i).2]⟩
    · intro i j hij
      apply (disjoint_ball_ball_iff one_pos one_pos).2
      rw [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs,cx,cx,cy,cy]
      have h := hs i j hij
      rw [← Real.sqrt_sq (show 0 ≤ (1 : ℝ)+1 by norm_num)]
      apply Real.sqrt_le_sqrt
      linarith
  have result := CircleInSquare4.lower_four (L+2) c pack
  norm_num [radical] at result
  linarith

theorem central_obstruction (z : Fin 4 → Point) {k : ℝ} (hk : 0 < k)
    (hkr : k * radius.val < 1) (hm : ∀ i, middle (z i))
    (hs : ∀ i j, i ≠ j → 4 ≤ 2*k^2*sqDist (z i) (z j)) : False := by
  let x (i : Fin 4) := k*((z i).1+(z i).2-(12-radius.val))
  let y (i : Fin 4) := k*((z i).1-(z i).2+radius.val)
  have size := four_centers (L:=2*(k*radius.val)) (by
    have := hm 0
    have r : 0 ≤ radius.val := by linarith [this.2.2.1,this.2.2.2]
    positivity) x y (fun i => by
      obtain ⟨l,u,_,_⟩ := hm i
      dsimp [x]
      exact ⟨mul_nonneg hk.le (by linarith),by nlinarith only [mul_nonneg hk.le (sub_nonneg.mpr u)]⟩)
    (fun i => by
      obtain ⟨_,_,l,u⟩ := hm i
      dsimp [y]
      exact ⟨mul_nonneg hk.le (by linarith),by nlinarith only [mul_nonneg hk.le (sub_nonneg.mpr u)]⟩)
    (fun i j hij => by
      have h := hs i j hij
      dsimp [x,y,sqDist] at *
      linarith only [h])
  linarith

end LeapsInBounds.Proofs.CircleInSquareEight
