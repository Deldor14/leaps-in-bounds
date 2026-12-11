module

public import LeapsInBounds.Proofs.ChromaticE6Cover
import Mathlib.Tactic

/-! # A 343-coloring of six-dimensional Euclidean space

The norm-seven Eisenstein coloring of Arman, Bondarenko, Prymak and
Radchenko (2024), using the six-dimensional projection of E₈. The
three residues distinguish sites up to a separating lattice direction. -/

namespace LeapsInBounds.Proofs.ChromaticNumberSix

open Finset ChromaticTripleLattice ChromaticE6

public theorem upper : ChromaticNumberSpace.UpperBound 6 343 := by
  classical
  choose site member best using nearest G
  let palette : (Fin 3 → Fin 7) ≃ Fin 343 := Fintype.equivOfCardEq (by simp)
  refine ⟨fun x => palette (color (site (embed ((103/10:ℝ) • x)))), ?_⟩
  intro x y hxy heq
  let p := embed ((103/10:ℝ) • x)
  let q := embed ((103/10:ℝ) • y)
  let s := site p
  let t := site q
  have length : dist q p = 103/10 := by
    dsimp [p,q]; rw [embed_dist,dist_smul₀,dist_comm y x,hxy,Real.norm_eq_abs]
    norm_num
  have equal : color s = color t := palette.injective heq
  obtain ⟨w,hw,zero,proj⟩ := direction (member p) (member q) equal
  by_cases same : w=0
  · have st : s = t := zero same
    obtain ⟨v,hv,nearP⟩ := covering ((103/10:ℝ) • x)
    obtain ⟨u,hu,nearQ⟩ := covering ((103/10:ℝ) • y)
    have P := (best p v hv).trans_lt nearP
    have Q := (best q u hu).trans_lt nearQ
    change dist p (point s) < 103/20 at P
    change dist q (point t) < 103/20 at Q
    rw [← st] at Q
    linarith only [P,Q,length,dist_triangle_right q p (point s)]
  · have sq := min_sq w hw same
    have sq' : (48:ℝ) ≤ ‖point w‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [point_apply] using (show (48:ℝ) ≤ ∑ i,(w i:ℝ)^2 by exact_mod_cast sq)
    have pos : 0 < ‖point w‖ := by nlinarith [norm_nonneg (point w)]
    have gap := projection_gap (member p) (member q) hw proj pos (best p) (best q)
    rw [length] at gap
    nlinarith only [sq',pos,gap]

end LeapsInBounds.Proofs.ChromaticNumberSix
