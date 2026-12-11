module

public import LeapsInBounds.Proofs.ChromaticE8Separation
public import LeapsInBounds.Proofs.ChromaticTriangleNineteen
import Mathlib.Tactic

/-! # A 45,619-coloring of ten-dimensional Euclidean space

Ivanov and Glushkova (2026), Theorem 4.7, combine an E₈ coloring with
a nineteen-color planar triangular grid. The rational block scales
below suffice for forbidden distance one. -/

namespace LeapsInBounds.Proofs.ChromaticNumberTen

open Finset ChromaticTripleLattice

private noncomputable def front (x : Space 10) : Space 8 :=
  WithLp.toLp 2 (fun i : Fin 8 => x (i.castLE (by decide)))

private noncomputable def back (x : Space 10) : Space 2 := !₂[x 8,x 9]

private theorem split_dist (x y : Space 10) :
    dist (front x) (front y)^2+dist (back x) (back y)^2=dist x y^2 := by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ,front,back,PiLp.sub_apply]; ring

public theorem upper : ChromaticNumberSpace.UpperBound 10 45619 := by
  classical
  obtain ⟨f,F⟩ := ChromaticE8.dichotomy
  obtain ⟨g,G⟩ := ChromaticTriangleNineteen.dichotomy
  let palette : ((Fin 4 → Fin 7) × Fin 19) ≃ Fin 45619 := Fintype.equivOfCardEq (by simp)
  refine ⟨fun x => palette (f ((43/10:ℝ) • front x),g ((16/5:ℝ) • back x)),?_⟩
  intro x y hxy heq
  have E := palette.injective heq
  obtain ⟨A,B⟩ := Prod.mk.inj E
  let a := dist (front x) (front y)
  let b := dist (back x) (back y)
  have sum : a^2+b^2=1 := by simpa [a,b,hxy] using split_dist x y
  have apos : 0≤a := dist_nonneg
  have bpos : 0≤b := dist_nonneg
  have amax : a≤1 := by nlinarith only [sum,sq_nonneg b,sq_nonneg (a-1)]
  have bmax : b≤1 := by nlinarith only [sum,sq_nonneg a,sq_nonneg (b-1)]
  have U := F _ _ A
  have V := G _ _ B
  rw [dist_smul₀,Real.norm_of_nonneg (by norm_num)] at U V
  change (43/10)*a≤4 ∨ 56/3≤((43/10)*a)^2 at U
  change (16/5)*b≤289/250 ∨ 16/5<(16/5)*b at V
  rcases U with small|far
  · rcases V with sm|bg
    · have h1 := (sq_le_sq₀ (by positivity) (show (0:ℝ)≤4 by norm_num)).mpr small
      have h2 := (sq_le_sq₀ (by positivity) (show (0:ℝ)≤289/250 by norm_num)).mpr sm
      nlinarith only [h1,h2,sum]
    · linarith only [bg,bmax]
  · have h := (sq_le_sq₀ apos (by norm_num)).mpr amax
    nlinarith only [far,h]

end LeapsInBounds.Proofs.ChromaticNumberTen
