module

public import LeapsInBounds.Proofs.ChromaticTripleLattice
import Mathlib.Tactic

/-! # A nineteen-color triangular grid with quantitative separation

An equilateral fundamental triangle is covered by the three disks about
its vertices of squared radius one third. The integral norm of an
equal-color site displacement is divisible by nineteen. -/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.ChromaticTriangleNineteen

open ChromaticTripleLattice

private def form (x y : ℝ) := x^2+x*y+y^2

private theorem triangle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (sum : x+y≤1) :
    form x y ≤ 1/3 ∨ form (x-1) y ≤ 1/3 ∨ form x (y-1) ≤ 1/3 := by
  by_contra! h
  obtain ⟨h0,h1,h2⟩ := h
  have H : (1-x-y)*(form x y-1/3)+x*(form (x-1) y-1/3)+y*(form x (y-1)-1/3) > 0 := by
    rcases lt_or_ge 0 (1-x-y) with pos|zero
    · positivity
    · by_cases X : 0<x
      · have A := mul_nonneg (show 0≤1-x-y by linarith) (sub_nonneg.mpr h0.le)
        have B := mul_pos X (sub_pos.mpr h1)
        have C := mul_nonneg hy (sub_nonneg.mpr h2.le)
        linarith only [A,B,C]
      · have A := mul_nonneg (show 0≤1-x-y by linarith) (sub_nonneg.mpr h0.le)
        have B := mul_nonneg hx (sub_nonneg.mpr h1.le)
        have C := mul_pos (show 0<y by linarith) (sub_pos.mpr h2)
        linarith only [A,B,C]
  dsimp [form] at H
  nlinarith only [H,sq_nonneg (x-y),sq_nonneg (x+y-2/3)]

private theorem rounds (x y : ℝ) : ∃ a b : ℤ, form (x-a) (y-b) ≤ 1/3 := by
  let i := ⌊x⌋
  let j := ⌊y⌋
  let u := x-i
  let v := y-j
  have u0 : 0≤u := sub_nonneg.mpr (Int.floor_le x)
  have v0 : 0≤v := sub_nonneg.mpr (Int.floor_le y)
  have u1 : u≤1 := (Int.fract_lt_one x).le
  have v1 : v≤1 := (Int.fract_lt_one y).le
  by_cases h : u+v≤1
  · rcases triangle u0 v0 h with A|B|C
    · exact ⟨i,j,A⟩
    · exact ⟨i+1,j,by push_cast; simpa [u,v,sub_add_eq_sub_sub] using B⟩
    · exact ⟨i,j+1,by push_cast; simpa [u,v,sub_add_eq_sub_sub] using C⟩
  · have H := triangle (sub_nonneg.mpr u1) (sub_nonneg.mpr v1) (show (1-u)+(1-v)≤1 by linarith)
    rcases H with A|B|C
    · exact ⟨i+1,j+1,by push_cast; dsimp [form,u,v] at A ⊢; nlinarith only [A]⟩
    · exact ⟨i,j+1,by push_cast; dsimp [form,u,v] at B ⊢; nlinarith only [B]⟩
    · exact ⟨i+1,j,by push_cast; dsimp [form,u,v] at C ⊢; nlinarith only [C]⟩

private def loc (a b : ℤ) : Space 2 := !₂[(a:ℝ)+(b:ℝ)/2, Real.sqrt 3*(b:ℝ)/2]

private theorem dist_sq (x y : Space 2) :
    dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]; rfl

private theorem close (p : Space 2) : ∃ a b : ℤ, dist p (loc a b) ≤ 289/500 := by
  let v := (2*p 1)/Real.sqrt 3
  let u := p 0-v/2
  obtain ⟨a,b,h⟩ := rounds u v
  have sqrt := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have py : p 1=Real.sqrt 3*v/2 := by dsimp [v]; field_simp
  have px : p 0=u+v/2 := by dsimp [u]; ring
  have eq : dist p (loc a b)^2 = form (u-a) (v-b) := by
    rw [dist_sq,px,py]
    simp [loc,form]
    linear_combination (v/2-(b:ℝ)/2)^2 * sqrt
  exact ⟨a,b,by nlinarith only [eq,h,sq_nonneg (dist p (loc a b)-289/500)]⟩

private def color (a b : ℤ) : Fin 19 := ⟨((a+8*b)%19).toNat,by omega⟩

private theorem center_gap {a b c d : ℤ} (hc : color a b=color c d) :
    loc a b=loc c d ∨ 19≤dist (loc a b) (loc c d)^2 := by
  let i := a-c
  let j := b-d
  have rem := congrArg Fin.val hc
  change ((a+8*b)%19).toNat=((c+8*d)%19).toNat at rem
  have div : 19 ∣ i+8*j := by dsimp [i,j]; omega
  by_cases zero : i=0 ∧ j=0
  · obtain ⟨A,B⟩ := zero
    exact Or.inl (by rw [sub_eq_zero.mp A,sub_eq_zero.mp B])
  obtain ⟨k,hk⟩ := div
  have divNorm : 19 ∣ i^2+i*j+j^2 := by
    refine ⟨k*(i-7*j)+3*j^2,?_⟩
    linear_combination (i-7*j)*hk
  have pos : 0 < i^2+i*j+j^2 := by
    by_cases h : i=0
    · have h' : j≠0 := fun hh => zero ⟨h,hh⟩
      simpa [h] using sq_pos_of_ne_zero h'
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg j,sq_nonneg (i+j)]
  have I : 19 ≤ i^2+i*j+j^2 := by omega
  have R : (19:ℝ)≤(i:ℝ)^2+(i:ℝ)*(j:ℝ)+(j:ℝ)^2 := by exact_mod_cast I
  refine Or.inr ?_
  rw [dist_sq]
  simp [loc]
  dsimp [i,j] at R
  push_cast at R
  have S := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  nlinarith only [R,show (Real.sqrt 3)^2*((b:ℝ)-d)^2=3*((b:ℝ)-d)^2 by rw [S]]

/-- For the same color, either the points are within one cell diameter
or their distance exceeds 16/5. -/
public theorem dichotomy : ∃ c : Space 2 → Fin 19, ∀ p q, c p=c q →
    dist p q ≤ 289/250 ∨ 16/5 < dist p q := by
  classical
  choose a b nearby using close
  refine ⟨fun p => color (a p) (b p),?_⟩
  intro p q eq
  let P := loc (a p) (b p)
  let Q := loc (a q) (b q)
  have hp : dist p P ≤ 289/500 := nearby p
  have hq : dist q Q ≤ 289/500 := nearby q
  rcases center_gap eq with same|apart
  · change P=Q at same
    rw [← same] at hq
    exact Or.inl (by linarith only [hp,hq,dist_triangle_right p q P])
  · change 19 ≤ (dist P Q)^2 at apart
    have B : 1089/250 < dist P Q := by nlinarith only [apart,dist_nonneg (x:=P) (y:=Q)]
    have t1 := dist_triangle P p q
    have t2 := dist_triangle P q Q
    rw [dist_comm P p] at t1
    exact Or.inr (by linarith only [hp,hq,B,t1,t2])

end LeapsInBounds.Proofs.ChromaticTriangleNineteen
