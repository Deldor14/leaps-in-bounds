module

public import LeapsInBounds.Proofs.ChromaticE6
import LeapsInBounds.Proofs.ChromaticE6Estimate
import LeapsInBounds.Proofs.ChromaticParityRounding
import Mathlib.Tactic

/-! # Weighted parity rounding for the six-dimensional section

The fifth-index coordinate represents three equal coordinates. Rounding
in the two parity layers leads to a weighted sum with one weight 1/3. -/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.ChromaticE6

open Finset ChromaticTripleLattice ChromaticParityGrid

private def weight (i : Fin 6) : ℝ := if i=Fin.last 5 then 1/3 else 1

private theorem weight_cast (i : Fin 5) : weight i.castSucc = 1 := ite_eq_right (Fin.castSucc_ne_last i)

private theorem weight_last : weight (Fin.last 5) = 1/3 := ite_eq_left rfl

private def bias (i : Fin 6) : ℝ := if i=Fin.last 5 then 3 else 1

private def candidate (u : Grid 6) (k : ℤ) : Grid 8 :=
  ![6*u 0+3*k,6*u 1+3*k,6*u 2+3*k,6*u 3+3*k,6*u 4+3*k,
    2*u 5+3*k,2*u 5+3*k,2*u 5+3*k]

private theorem member (u : Grid 6) (k : ℤ) (even : Even (∑ i,u i)) : candidate u k ∈ G := by
  refine ⟨(ChromaticE8.mem_iff _).mpr ⟨?_,?_⟩,?_,rfl,rfl⟩
  · intro i; fin_cases i <;> norm_num [candidate] <;> omega
  · obtain ⟨t,ht⟩ := even
    simp [Fin.sum_univ_succ] at ht
    simp [candidate,Fin.sum_univ_succ]; omega
  · intro i; fin_cases i <;> norm_num [first,candidate] <;> omega

private def err (y : Fin 6 → ℝ) (u : Grid 6) (k : ℤ) (i : Fin 6) :=
  y i-((u i:ℝ)+(k:ℝ)*bias i/2)

private theorem repair (y : Fin 6 → ℝ) (u : Grid 6) (k : ℤ)
    (j : Fin 6) (hj : |err y u k j| ≤ 1/2) :
    ∃ v : Grid 6, Even (∑ i,v i) ∧ (∑ i,weight i*(err y v k i)^2) ≤
      (∑ i,weight i*(err y u k i)^2)+weight j*(1-2*|err y u k j|) := by
  classical
  by_cases even : Even (∑ i,u i)
  · refine ⟨u,even,le_add_of_nonneg_right (mul_nonneg ?_ (by linarith only [hj]))⟩
    unfold weight; split <;> norm_num
  let d : ℤ := if 0 ≤ err y u k j then 1 else -1
  let v : Grid 6 := fun i => u i+if j=i then d else 0
  have ev : Even (∑ i,v i) := by
    simp only [v,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    rw [Int.even_iff] at even ⊢
    dsimp [d]; split <;> omega
  refine ⟨v,ev,?_⟩
  have sq (i) : weight i*(err y v k i)^2 = weight i*(err y u k i)^2+
      (if j=i then weight j*(1-2*|err y u k j|) else 0) := by
    by_cases same : j=i
    · subst i; simp only [ite_true]
      have E : err y v k j = err y u k j - d := by simp [err,v]; ring
      rw [E]
      by_cases pos : 0 ≤ err y u k j
      · simp [d,pos,abs_of_nonneg pos]; ring
      · simp [d,pos,abs_of_nonpos (le_of_not_ge pos)]; ring
    · simp [err,v,same]
  simp only [sq,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,le_refl]

private theorem split_sum (f : Fin 6 → ℝ) :
    (∑ i, weight i*(f i)^2) = (∑ i : Fin 5,(f i.castSucc)^2)+(f (Fin.last 5))^2/3 := by
  rw [Fin.sum_univ_castSucc]
  simp only [weight_cast,weight_last,one_mul]; ring

private theorem selection (y : Fin 6 → ℝ) :
    ∃ (z : Grid 6) (k : ℤ), Even (∑ i,z i) ∧ (∑ i,weight i*(err y z k i)^2) ≤ 73/100 := by
  let a (i : Fin 6) := |residual (y i)|
  let u : Grid 6 := fun i => rounded (y i)
  let v : Grid 6 := fun i => halfBase (y i) - if i=Fin.last 5 then 1 else 0
  have ha (i) : 0 ≤ a i ∧ a i ≤ 1/2 := ⟨abs_nonneg _,abs_residual _⟩
  have raw (i) : |err y u 0 i|=a i := by simp [err,u,a,ChromaticParityGrid.residual]
  have half (i) : |err y v 1 i|=1/2-a i := by
    have H := half_error (y i)
    by_cases hi : i=Fin.last 5
    · simpa [err,v,bias,hi,a, show ∀ x:ℝ,x-1+3/2=x+1/2 by intro x; ring] using H
    · simpa only [err,v,bias,ite_eq_right hi,sub_zero,Int.cast_one,one_mul,a] using H
  have cost (f : Fin 6 → ℝ) :
      (∑ i,weight i*(f i)^2) = (∑ i : Fin 5, |f i.castSucc|^2)+|f (Fin.last 5)|^2/3 := by
    simpa only [sq_abs] using split_sum f
  have U := cost (err y u 0)
  have V := cost (err y v 1)
  simp only [raw] at U
  simp only [half] at V
  obtain H|H|H|H := ChromaticE6Estimate.choose_six (fun i => a i.castSucc)
    (fun i => ha _) (a (Fin.last 5)) (ha _)
  · obtain ⟨j,h⟩ := H
    obtain ⟨z,e,c⟩ := repair y u 0 j.castSucc (by rw [raw]; exact (ha _).2)
    rw [U,raw] at c
    rw [weight_cast,one_mul] at c
    exact ⟨z,0,e,by linarith only [c,h]⟩
  · obtain ⟨z,e,c⟩ := repair y u 0 (Fin.last 5) (by rw [raw]; exact (ha _).2)
    rw [U,raw] at c
    rw [weight_last] at c
    exact ⟨z,0,e,by linarith only [c,H]⟩
  · obtain ⟨j,h⟩ := H
    obtain ⟨z,e,c⟩ := repair y v 1 j.castSucc (by rw [half]; linarith [(ha j.castSucc).1])
    rw [V,half] at c
    rw [weight_cast,one_mul] at c
    exact ⟨z,1,e,by linarith only [c,h]⟩
  · obtain ⟨z,e,c⟩ := repair y v 1 (Fin.last 5) (by rw [half]; linarith [(ha (Fin.last 5)).1])
    rw [V,half] at c
    rw [weight_last] at c
    exact ⟨z,1,e,by linarith only [c,H]⟩

/-- The diagonal subspace of the last three coordinates is an isometric copy of ℝ⁶. -/
def embed (x : Space 6) : Space 8 := WithLp.toLp 2
  ![x 0,x 1,x 2,x 3,x 4,x 5/Real.sqrt 3,x 5/Real.sqrt 3,x 5/Real.sqrt 3]

theorem embed_dist (x y : Space 6) : dist (embed x) (embed y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  have block (a b : ℝ) : 3*(a/Real.sqrt 3-b/Real.sqrt 3)^2 = (a-b)^2 := by
    rw [← sub_div,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    ring
  simp [Fin.sum_univ_succ,embed,PiLp.sub_apply]
  linarith only [block (x 5) (y 5)]

/-- A nearest site in the section is within 103/20 of each embedded point. -/
theorem covering (x : Space 6) : ∃ z ∈ G, dist (embed x) (point z) < 103/20 := by
  let p := embed x
  let y : Fin 6 → ℝ := ![p 0/6,p 1/6,p 2/6,p 3/6,p 4/6,p 5/2]
  obtain ⟨u,k,even,bound⟩ := selection y
  let z := candidate u k
  refine ⟨z,member u k even,?_⟩
  have total : dist p (point z)^2 = 36*(∑ i,weight i*(err y u k i)^2) := by
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_succ,y,p,embed,z,candidate,err,weight,bias,PiLp.sub_apply]
    ring
  change dist p (point z) < 103/20
  nlinarith only [total,bound,sq_nonneg (dist p (point z)-103/20)]

end LeapsInBounds.Proofs.ChromaticE6
