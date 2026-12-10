module

public import LeapsInBounds.Proofs.ChromaticParityGrid
import Mathlib.Tactic

/-! # The norm-seven Eisenstein map on E₈

In two blocks of four coordinates, the map below is twice multiplication
by the conjugate of the norm-seven Eisenstein integer used by Arman,
Bondarenko, Prymak and Radchenko (2024). We give its integral matrix,
the four independent congruences modulo seven, and its Euclidean
projection identity explicitly. -/

@[expose] public section

namespace LeapsInBounds.Proofs.ChromaticE8

open Finset ChromaticTripleLattice ChromaticParityGrid
open scoped RealInnerProductSpace

abbrev L := lattice (univ : Finset (Fin 8))

/-- In doubled coordinates, all entries have the same parity and their sum is divisible by four. -/
theorem mem_iff (z : Grid 8) : z ∈ L ↔
    (∀ i, z i % 2 = z 0 % 2) ∧ (∑ i, z i) % 4 = 0 := by
  constructor
  · rintro ⟨u,k,even,rep⟩
    simp only [shift,mem_univ,ite_true,mul_one] at rep
    constructor
    · intro i; have hi := rep i; have h0 := rep 0; omega
    · simp only [rep,sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      obtain ⟨b,hb⟩ := even
      omega
  · rintro ⟨parity,total⟩
    let k := z 0 % 2
    let u : Grid 8 := fun i => (z i-k)/2
    have form (i) : z i=2*u i+k := by
      have h := parity i; dsimp [u,k]; omega
    refine ⟨u,k,?_,fun i => by simpa [shift] using form i⟩
    have sum : ∑ i, z i = 2*(∑ i,u i)+8*k := by
      conv_lhs => arg 2; ext i; rw [form i]
      simp [sum_add_distrib,← Finset.mul_sum]
    rw [Int.even_iff]; omega

/-- Twice the conjugate norm-seven map, applied to each quaternionic block. -/
def T (z : Grid 8) : Grid 8 :=
  ![5*z 0+z 1+z 2+z 3, -z 0+5*z 1+z 2-z 3,
    -z 0-z 1+5*z 2+z 3, -z 0+z 1-z 2+5*z 3,
    5*z 4+z 5+z 6+z 7, -z 4+5*z 5+z 6-z 7,
    -z 4-z 5+5*z 6+z 7, -z 4+z 5-z 6+5*z 7]

private def halfT (z : Grid 8) : Grid 8 := fun i => T z i / 2

set_option maxHeartbeats 900000 in
private theorem halfT_lattice {z : Grid 8} (hz : z ∈ L) :
    halfT z ∈ L ∧ ∀ i, 2 * halfT z i = T z i := by
  obtain ⟨h,hs⟩ := (mem_iff z).mp hz
  have p1 := h 1
  have p2 := h 2
  have p3 := h 3
  have p4 := h 4
  have p5 := h 5
  have p6 := h 6
  have p7 := h 7
  simp [Fin.sum_univ_succ] at hs
  have full (i) : 2*halfT z i = T z i := by
    fin_cases i <;> norm_num [halfT,T] <;> omega
  refine ⟨(mem_iff _).mpr ⟨?_,?_⟩,full⟩
  · intro j
    fin_cases j <;> norm_num [halfT,T] <;> omega
  · have sum : ∑ i,halfT z i = (z 0+3*z 1+3*z 2+3*z 3)+(z 4+3*z 5+3*z 6+3*z 7) := by
      have H : 2*(∑ i,halfT z i) = ∑ i,T z i := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun i _ => full i
      simp [T,Fin.sum_univ_succ] at H ⊢
      omega
    rw [sum]; omega

private theorem T_sub (z w : Grid 8) : T (z-w) = T z-T w := by
  ext i; fin_cases i <;> simp [T,Pi.sub_apply] <;> ring

def pick : Fin 4 → Fin 8 := ![0,1,4,5]

def color (z : Grid 8) (i : Fin 4) : Fin 7 :=
  ⟨(T z (pick i) % 7).toNat, by omega⟩

private theorem congruences {s t : Grid 8} (eq : color s = color t) :
    ∀ j, T (t-s) j % 7 = 0 := by
  let d := t-s
  have seed (i : Fin 4) : T d (pick i) % 7 = 0 := by
    have e := congrArg Fin.val (congrFun eq i)
    change (T s (pick i) % 7).toNat = (T t (pick i) % 7).toNat at e
    dsimp [d]; rw [T_sub]; change (T t (pick i) - T s (pick i)) % 7 = 0; omega
  have s0 := seed 0
  have s1 := seed 1
  have s4 := seed 2
  have s5 := seed 3
  simp [pick,T] at s0 s1 s4 s5
  intro j
  change T d j % 7 = 0
  fin_cases j <;> norm_num [T] <;> omega

/-- Equal colors produce a lattice direction whose inner product with
the site difference is five halves its squared length. -/
theorem direction {s t : Grid 8} (hs : s ∈ L) (ht : t ∈ L) (eq : color s = color t) :
    ∃ w ∈ L, (w = 0 → s = t) ∧ ⟪point (t-s),point w⟫ = (5/2:ℝ)*‖point w‖^2 ∧
      ∀ i, 14*w i = T (t-s) i := by
  let d := t-s
  let v := halfT d
  let w : Grid 8 := fun i => v i / 7
  obtain ⟨hv,full⟩ := halfT_lattice (L.sub_mem ht hs)
  have div (i) : 7*w i = v i := by
    have k := congruences eq i
    have hh := full i
    change 2*v i=T (t-s) i at hh
    dsimp [w]; omega
  have hw : w ∈ L := by
    have hm := L.sub_mem (L.add_mem (four_mem univ w) (four_mem univ w)) hv
    have delta : (w+w+w+w)+(w+w+w+w)-halfT (t-s) = w := by
      funext i; change _ + _ + _ + _ + (_ + _ + _ + _) - v i = w i
      linarith only [div i]
    rwa [delta] at hm
  have coord (i) : 14*w i = T d i := by linarith only [div i,full i]
  have dot : ∑ i, d i*T d i = 5 * ∑ i, (d i)^2 := by
    simp [Fin.sum_univ_succ,T]; ring
  have norm : ∑ i, (T d i)^2 = 28 * ∑ i, (d i)^2 := by
    simp [Fin.sum_univ_succ,T]; ring
  have rel : 2*(∑ i, d i*w i) = 5*∑ i, (w i)^2 := by
    have D : ∑ i, d i*T d i = 14*(∑ i,d i*w i) := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; rw [← coord]; ring
    have N : ∑ i, (T d i)^2 = 196*(∑ i,(w i)^2) := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; rw [← coord]; ring
    linarith only [D,N,dot,norm]
  refine ⟨w,hw,?_,?_,coord⟩
  · intro zero
    have all (i) : T d i = 0 := by rw [← coord,zero]; simp
    simp only [all,zero_pow (by decide : 2≠0),sum_const_zero] at norm
    have hsum : ∑ i, (d i)^2 = 0 := by omega
    have hj (i) := single_le_sum (s := univ) (f := fun j => (d j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
    have hzero : d=0 := by funext i; have H := hj i; rw [hsum] at H; simpa using H
    exact (sub_eq_zero.mp hzero).symm
  · have R : (2:ℝ)*(∑ i, (d i:ℝ)*(w i:ℝ)) = 5*∑ i, (w i:ℝ)^2 := by exact_mod_cast rel
    change ⟪point d,point w⟫ = _
    rw [PiLp.inner_apply,EuclideanSpace.real_norm_sq_eq]
    simpa [point_apply,Real.inner_apply,mul_comm] using (show
      (∑ i,(d i:ℝ)*(w i:ℝ))=(5/2:ℝ)*∑ i,(w i:ℝ)^2 by linarith only [R])

end LeapsInBounds.Proofs.ChromaticE8
