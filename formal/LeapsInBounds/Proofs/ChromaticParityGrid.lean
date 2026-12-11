module

public import LeapsInBounds.Proofs.ChromaticTripleLattice
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-! # An even-sum lattice and its half-integral translate

In doubled coordinates a lattice point is `2u + kε`, where the coordinate
sum of the integer vector `u` is even and `ε` indicates an even-sized
set of coordinates. -/

@[expose] public section

namespace LeapsInBounds.Proofs.ChromaticParityGrid

open Finset ChromaticTripleLattice

def shift {n} (A : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ A then 1 else 0

def lattice {n} (A : Finset (Fin n)) : AddSubgroup (Grid n) where
  carrier := {z | ∃ (u : Grid n) (k : ℤ), Even (∑ i, u i) ∧ ∀ i, z i = 2*u i + k*shift A i}
  zero_mem' := ⟨0,0,by simp,fun _ => by simp⟩
  add_mem' := by
    rintro a b ⟨u,k,hu,ha⟩ ⟨v,l,hv,hb⟩
    exact ⟨u+v,k+l,by simpa [Pi.add_apply,Finset.sum_add_distrib] using hu.add hv,fun i => by
      change a i+b i=2*(u i+v i)+(k+l)*shift A i
      rw [ha,hb]; ring⟩
  neg_mem' := by
    rintro a ⟨u,k,hu,ha⟩
    exact ⟨-u,-k,by simpa [Pi.neg_apply] using hu.neg,fun i => by
      change -a i=2*(-u i)+ -k*shift A i
      rw [ha]; ring⟩

theorem four_mem {n} (A : Finset (Fin n)) (z : Grid n) : z+z+z+z ∈ lattice A := by
  refine ⟨fun i => 2*z i,0,?_,fun i => ?_⟩
  · rw [← Finset.mul_sum]; exact even_two_mul _
  · change z i+z i+z i+z i=2*(2*z i)+0*shift A i
    ring

private theorem sum_shift {n} (A : Finset (Fin n)) : ∑ i, shift A i = A.card := by
  classical
  simp [shift]

private theorem even_nonzero_sq {n} (u : Grid n) (even : Even (∑ i, u i)) (ne : u ≠ 0) :
    (2 : ℤ) ≤ ∑ i, (u i)^2 := by
  obtain ⟨j,hj⟩ : ∃ j,u j ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  have pos : 0 < ∑ i, (u i)^2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  have eq : (∑ i, (u i)^2) ≡ ∑ i, u i [ZMOD 2] :=
    Int.ModEq.sum fun i _ => Int.sq_emod_two (u i)
  rw [Int.even_iff] at even
  change _ % 2 = _ % 2 at eq
  omega

/-- The nonzero doubled lattice vectors have squared length at least eight. -/
theorem min_sq {n} {A : Finset (Fin n)} (evenA : Even A.card) (many : 8 ≤ A.card)
    (z : Grid n) (hz : z ∈ lattice A) (hn : z ≠ 0) : (8 : ℤ) ≤ ∑ i, (z i)^2 := by
  obtain ⟨u,k,even,rep⟩ := hz
  rcases Int.even_or_odd k with ⟨l,hl⟩ | odd
  · let v : Grid n := fun i => u i+l*shift A i
    have form (i) : z i=2*v i := by rw [rep,hl]; dsimp [v]; ring
    have eA : Even (A.card : ℤ) := by exact_mod_cast evenA
    have ev : Even (∑ i, v i) := by
      simp only [v,sum_add_distrib,← Finset.mul_sum,sum_shift]
      exact even.add (eA.mul_left l)
    have nv : v ≠ 0 := by
      intro eq
      apply hn
      funext i
      simp [form,eq]
    have bound := even_nonzero_sq v ev nv
    calc 8 ≤ 4 * (∑ i, v i ^ 2) := by omega
         _ = ∑ i, (z i)^2 := by rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; rw [form]; ring
  · have one (i) (hi : i ∈ A) : (1:ℤ) ≤ (z i)^2 := by
      have zi := rep i
      simp [shift,hi] at zi
      obtain ⟨l,hl⟩ := odd
      have nz : z i ≠ 0 := by omega
      exact sq_pos_of_ne_zero nz
    calc (8:ℤ) ≤ A.card := by exact_mod_cast many
         _ = ∑ _i ∈ A, (1:ℤ) := by simp
         _ ≤ ∑ i ∈ A, (z i)^2 := sum_le_sum one
         _ ≤ ∑ i, (z i)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ A) (by intros; positivity)

theorem shortest {n} {A : Finset (Fin n)} (evenA : Even A.card) (many : 8 ≤ A.card)
    (z : Grid n) (hz : z ∈ lattice A) (hn : z ≠ 0) : (113:ℝ)/20 < 2 * ‖point z‖ := by
  have hh := min_sq evenA many z hz hn
  have realSq : (8:ℝ) ≤ ‖point z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [point_apply] using (show (8:ℝ) ≤ ∑ i, (z i:ℝ)^2 by exact_mod_cast hh)
  nlinarith [norm_nonneg (point z), sq_nonneg (‖point z‖-113/40)]

end LeapsInBounds.Proofs.ChromaticParityGrid
