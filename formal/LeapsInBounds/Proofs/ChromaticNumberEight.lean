module

public import LeapsInBounds.Proofs.ChromaticE8
import LeapsInBounds.Proofs.ChromaticParityRounding
import Mathlib.Tactic

/-! # A 2401-coloring of eight-dimensional Euclidean space

This formalizes the E₈ instance of the Eisenstein-lattice coloring of
Arman, Bondarenko, Prymak and Radchenko (2024). The covering estimate
uses explicit rounding, and four coordinate residues encode the colors. -/

namespace LeapsInBounds.Proofs.ChromaticNumberEight

open Finset ChromaticTripleLattice ChromaticParityGrid ChromaticE8

public theorem upper : ChromaticNumberSpace.UpperBound 8 2401 := by
  classical
  choose site member best using nearest L
  let palette : (Fin 4 → Fin 7) ≃ Fin 2401 := Fintype.equivOfCardEq (by simp)
  refine ⟨fun x => palette (color (site ((41/10:ℝ) • x))), ?_⟩
  intro x y hxy heq
  let p := (41/10:ℝ) • x
  let q := (41/10:ℝ) • y
  let s := site p
  let t := site q
  have length : dist q p = 41/10 := by
    dsimp [p,q]; rw [dist_smul₀,dist_comm y x,hxy,Real.norm_eq_abs]
    norm_num
  have equal : color s = color t := palette.injective heq
  obtain ⟨w,hw,zero,proj,_⟩ := direction (member p) (member q) equal
  by_cases same : w=0
  · have st : s = t := zero same
    obtain ⟨v,hv,nearP⟩ := covering_eight p
    obtain ⟨u,hu,nearQ⟩ := covering_eight q
    have P := (best p v hv).trans nearP
    have Q := (best q u hu).trans nearQ
    change dist p (point s) ≤ 2 at P
    change dist q (point t) ≤ 2 at Q
    rw [← st] at Q
    linarith only [P,Q,length,dist_triangle_right q p (point s)]
  · have sq := min_sq (A := (univ:Finset (Fin 8))) (by decide) (by decide) w hw same
    have sq' : (8:ℝ) ≤ ‖point w‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [point_apply] using (show (8:ℝ) ≤ ∑ i,(w i:ℝ)^2 by exact_mod_cast sq)
    have pos : 0 < ‖point w‖ := by nlinarith [norm_nonneg (point w)]
    have gap := projection_gap (member p) (member q) hw proj pos (best p) (best q)
    rw [length] at gap
    nlinarith only [sq',pos,gap]

end LeapsInBounds.Proofs.ChromaticNumberEight
