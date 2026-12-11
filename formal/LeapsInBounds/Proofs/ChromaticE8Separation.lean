module

public import LeapsInBounds.Proofs.ChromaticE8
import LeapsInBounds.Proofs.ChromaticParityRounding
import Mathlib.Tactic

/-! # Two supporting directions for the norm-seven E₈ coloring

This is the lower-bound part of Ivanov and Glushkova's Eisenstein
identity for this particular lattice. Two nearest-site inequalities
give the needed separation without enumerating Voronoi vertices. -/

namespace LeapsInBounds.Proofs.ChromaticE8

open Finset ChromaticTripleLattice ChromaticParityGrid
open scoped RealInnerProductSpace

private theorem scale_sq (d w : Grid 8) (coord : ∀ i,14*w i=T d i) :
    ‖point d‖^2=7*‖point w‖^2 := by
  have norm : ∑ i,(T d i)^2=28*∑ i,(d i)^2 := by simp [Fin.sum_univ_succ,T]; ring
  have scaled : ∑ i,(T d i)^2=196*∑ i,(w i)^2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; rw [← coord]; ring
  have eq : ∑ i,(d i)^2=7*∑ i,(w i)^2 := by linarith only [norm,scaled]
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [point_apply]; exact_mod_cast eq

private theorem slab {s t b : Grid 8} (hs : s ∈ L) (ht : t ∈ L) (hb : b ∈ L)
    {p q : Space 8} (hp : ∀ w ∈ L, dist p (point s) ≤ dist p (point w))
    (hq : ∀ w ∈ L, dist q (point t) ≤ dist q (point w)) :
    ⟪point (t-s),point b⟫-‖point b‖^2 ≤ ⟪q-p,point b⟫ := by
  have P := facet hs hb hp
  have Q := facet ht (L.neg_mem hb) hq
  rw [point_neg,inner_neg_right,norm_neg] at Q
  have bal : q-p = (q-point t)+(point t-point s)-(p-point s) := by abel
  rw [bal,inner_sub_left,inner_add_left,← point_sub]
  linarith only [P,Q]

/-- Points assigned the same four residues either lie in one cell of diameter
four or have squared separation at least 56/3. -/
public theorem dichotomy : ∃ c : Space 8 → (Fin 4 → Fin 7), ∀ p q, c p=c q →
    dist p q ≤ 4 ∨ 56/3 ≤ (dist p q)^2 := by
  classical
  choose site mem best using nearest L
  refine ⟨fun p => color (site p),?_⟩
  intro p q eq
  let s := site p
  let t := site q
  obtain ⟨w,hw,zero,proj,coord⟩ := direction (mem p) (mem q) eq
  by_cases same : w=0
  · have st : s=t := zero same
    obtain ⟨u,hu,nearP⟩ := covering_eight p
    obtain ⟨v,hv,nearQ⟩ := covering_eight q
    have P := (best p u hu).trans nearP
    have Q := (best q v hv).trans nearQ
    change dist p (point s) ≤ 2 at P
    change dist q (point t) ≤ 2 at Q
    rw [← st] at Q
    exact Or.inl (by linarith only [P,Q,dist_triangle_right p q (point s)])
  let d := t-s
  let b := d-(w+w)
  have hd : d ∈ L := L.sub_mem (mem q) (mem p)
  have hb : b ∈ L := L.sub_mem hd (L.add_mem hw hw)
  let W := point w
  let D := point d
  let B := point b
  change ⟪D,W⟫ = (5/2:ℝ)*‖W‖^2 at proj
  have dn : ‖D‖^2=7*‖W‖^2 := scale_sq d w coord
  have br : B=D-(2:ℝ) • W := by simp [B,b,D,W,point_sub,point_add,two_smul]
  have bn : ‖B‖^2=‖W‖^2 := by
    rw [br,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by norm_num)]
    nlinarith only [dn,proj]
  have db : ⟪D,B⟫=2*‖W‖^2 := by
    rw [br,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linarith only [dn,proj]
  have wb : ⟪W,B⟫=‖W‖^2/2 := by
    rw [br,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm D W]
    linarith only [proj]
  have a := slab (mem p) (mem q) hw (best p) (best q)
  have c := slab (mem p) (mem q) hb (best p) (best q)
  change ⟪D,W⟫-‖W‖^2 ≤ ⟪q-p,W⟫ at a
  change ⟪D,B⟫-‖B‖^2 ≤ ⟪q-p,B⟫ at c
  let V := (4:ℝ) • W+B
  have vn : ‖V‖^2=21*‖W‖^2 := by
    rw [show V=(4:ℝ) • W+B from rfl,norm_add_sq_real,real_inner_smul_left,norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith only [wb,bn]
  have cs := real_inner_le_norm (q-p) V
  change ⟪q-p,(4:ℝ) • W+B⟫ ≤ ‖q-p‖*‖V‖ at cs
  rw [inner_add_right,real_inner_smul_right] at cs
  have bd : 7*‖W‖^2 ≤ ‖q-p‖*‖V‖ := by linarith only [a,c,cs,proj,db,bn]
  have sq := (sq_le_sq₀ (by positivity) (by positivity)).mpr bd
  rw [mul_pow,mul_pow,vn] at sq
  have short := min_sq (A := (univ:Finset (Fin 8))) (by decide) (by decide) w hw same
  have short' : (8:ℝ) ≤ ‖W‖^2 := by
    dsimp [W]; rw [EuclideanSpace.real_norm_sq_eq]; simp only [point_apply]; exact_mod_cast short
  have prod : (7*‖W‖^2-3*‖q-p‖^2)*‖W‖^2 ≤ 0 := by nlinarith only [sq]
  have ratio : 7*‖W‖^2-3*‖q-p‖^2 ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge prod) (mul_pos h (by linarith only [short']))
  exact Or.inr (by rw [dist_comm,dist_eq_norm]; linarith only [ratio,short'])

end LeapsInBounds.Proofs.ChromaticE8
