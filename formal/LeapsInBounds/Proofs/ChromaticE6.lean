module

public import LeapsInBounds.Proofs.ChromaticE8
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-! # A six-dimensional section for the Eisenstein coloring

Project the last three coordinates of the doubled E₈ lattice to their
common mean and multiply by three. We use the resulting integer
congruences directly. The norm-seven map preserves this section, where
three independent residues suffice. -/

@[expose] public section

namespace LeapsInBounds.Proofs.ChromaticE6

open Finset ChromaticTripleLattice
open scoped RealInnerProductSpace

def first (i : Fin 5) : Fin 8 := i.castLE (by decide)

def G : AddSubgroup (Grid 8) where
  carrier := {z | z ∈ ChromaticE8.L ∧ (∀ i : Fin 5, 3 ∣ z (first i)) ∧ z 5=z 6 ∧ z 5=z 7}
  zero_mem' := ⟨ChromaticE8.L.zero_mem,fun _ => dvd_zero _,rfl,rfl⟩
  add_mem' := by
    rintro u v ⟨hu,du,a,b⟩ ⟨hv,dv,c,d⟩
    exact ⟨ChromaticE8.L.add_mem hu hv,fun i => dvd_add (du i) (dv i),
      congrArg₂ (·+·) a c,congrArg₂ (·+·) b d⟩
  neg_mem' := by
    rintro u ⟨hu,du,a,b⟩
    exact ⟨ChromaticE8.L.neg_mem hu,fun i => dvd_neg.mpr (du i),congrArg Neg.neg a,congrArg Neg.neg b⟩

private theorem sum_split (f : Fin 8 → ℤ) :
    ∑ i, f i = (∑ i : Fin 5,f (first i)) + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ,first]; ring

/-- A nonzero vector of the scaled section has squared length at least 48. -/
theorem min_sq (z : Grid 8) (hz : z ∈ G) (ne : z ≠ 0) : (48:ℤ) ≤ ∑ i,(z i)^2 := by
  obtain ⟨hL,div,h6,h7⟩ := hz
  obtain ⟨par,total⟩ := (ChromaticE8.mem_iff z).mp hL
  rw [sum_split,← h6,← h7] at total
  rw [sum_split]
  simp only [← h6,← h7]
  by_cases even : z 0 % 2 = 0
  · let a (i : Fin 5) := z (first i)/6
    let b := z 5/2
    have A (i) : z (first i) = 6*a i := by
      have P := par (first i); obtain ⟨v,hv⟩ := div i; dsimp [a]; omega
    have B : z 5=2*b := by have P := par 5; dsimp [b]; omega
    have S : (∑ i : Fin 5,z (first i)) = 6*∑ i,a i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => A i
    have N : (∑ i : Fin 5,(z (first i))^2) = 36*∑ i,(a i)^2 := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; rw [A]; ring
    rw [S,B] at total
    have parity : (∑ i, (a i)^2) ≡ ∑ i,a i [ZMOD 2] :=
      Int.ModEq.sum fun i _ => Int.sq_emod_two (a i)
    change _ % 2 = _ % 2 at parity
    have pb := Int.sq_emod_two b
    have sum0 : 0 ≤ ∑ i,(a i)^2 := sum_nonneg fun i _ => sq_nonneg _
    by_cases nontriv : ∃ i,a i ≠ 0
    · obtain ⟨i,hi⟩ := nontriv
      have pos := (sq_pos_of_ne_zero hi).trans_le
        (single_le_sum (s := univ) (f := fun j => (a j)^2) (fun j _ => sq_nonneg _) (mem_univ i))
      have four : 4 ≤ 3*(∑ i,(a i)^2)+b^2 := by have h := sq_nonneg b; omega
      rw [N,B]; linarith only [four]
    · push Not at nontriv
      have hn : b ≠ 0 := by
        intro hb
        apply ne; funext j
        have zi (i : Fin 5) : z (first i)=0 := by rw [A,nontriv]; simp
        have e0 := zi 0; have e1 := zi 1; have e2 := zi 2; have e3 := zi 3; have e4 := zi 4
        have eb : z 5 = 0 := by rw [B,hb]; norm_num
        fin_cases j
        · exact e0
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact eb
        · exact h6.symm.trans eb
        · exact h7.symm.trans eb
      have su : ∑ i, a i = 0 := by simp [nontriv]
      have absb : 2 ≤ |b| := by rw [le_abs]; omega
      have b4 := (sq_le_sq₀ (by decide : (0:ℤ)≤2) (abs_nonneg b)).mpr absb
      rw [sq_abs] at b4
      rw [N,B]; nlinarith only [b4,sum0]
  · have A (i : Fin 5) : 9 ≤ (z (first i))^2 := by
      obtain ⟨v,hv⟩ := div i
      have P := par (first i)
      have nv : v ≠ 0 := by omega
      have one : (1:ℤ) ≤ v^2 := sq_pos_of_ne_zero nv
      rw [hv]; nlinarith only [one]
    have zn : z 5 ≠ 0 := by have P := par 5; omega
    have B : 1 ≤ (z 5)^2 := sq_pos_of_ne_zero zn
    have S := sum_le_sum (s := univ) (fun i _ => A i)
    norm_num at S
    linarith only [S,B]

def color (z : Grid 8) (i : Fin 3) : Fin 7 := ChromaticE8.color z (i.castLE (by decide))

private theorem fourth (z : Grid 8) (hz : z ∈ G) :
    (ChromaticE8.color z 3).val = (4*(ChromaticE8.color z 2).val)%7 := by
  obtain ⟨_,_,a,b⟩ := hz
  simp [ChromaticE8.color,ChromaticE8.pick,ChromaticE8.T,← a,← b]
  omega

/-- Three residues determine a separating lattice direction in the section. -/
theorem direction {s t : Grid 8} (hs : s ∈ G) (ht : t ∈ G) (eq : color s = color t) :
    ∃ w ∈ G, (w=0 → s=t) ∧ ⟪point (t-s),point w⟫ = (5/2:ℝ)*‖point w‖^2 := by
  have e0 := congrFun eq 0; have e1 := congrFun eq 1; have e2 := congrFun eq 2
  change ChromaticE8.color s 0 = ChromaticE8.color t 0 at e0
  change ChromaticE8.color s 1 = ChromaticE8.color t 1 at e1
  change ChromaticE8.color s 2 = ChromaticE8.color t 2 at e2
  have full : ChromaticE8.color s = ChromaticE8.color t := by
    funext j; fin_cases j
    · exact e0
    · exact e1
    · exact e2
    · apply Fin.ext
      change (ChromaticE8.color s 3).val = (ChromaticE8.color t 3).val
      rw [fourth s hs,fourth t ht,e2]
  obtain ⟨w,hw,zero,proj,coord⟩ := ChromaticE8.direction hs.1 ht.1 full
  let d := t-s
  obtain ⟨_,D,A,B⟩ := G.sub_mem ht hs
  change ∀ i : Fin 5,3 ∣ d (first i) at D
  change d 5=d 6 at A
  change d 5=d 7 at B
  change ∀ i,14*w i = ChromaticE8.T d i at coord
  have c5 := coord 5; have c6 := coord 6; have c7 := coord 7
  simp [ChromaticE8.T,← A,← B] at c5 c6 c7
  refine ⟨w,⟨hw,?_,by omega,by omega⟩,zero,proj⟩
  have f0 := D 0; have f1 := D 1; have f2 := D 2; have f3 := D 3; have f4 := D 4
  simp [first] at f0 f1 f2 f3 f4
  intro i
  have c := coord (first i)
  fin_cases i <;> norm_num [first,ChromaticE8.T,← A,← B] at c ⊢ <;> omega

end LeapsInBounds.Proofs.ChromaticE6
