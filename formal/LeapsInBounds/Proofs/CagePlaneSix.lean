module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Bruck–Ryser for rational incidence Gram matrices

The Bruck–Ryser argument compares the incidence norm with quaternion
multiplication on a rational space of dimension divisible by four.
Row multilinearity of the determinant chooses signs that preserve
invertibility. The input is a rational incidence Gram identity.

The classical source is Bruck and Ryser, *The nonexistence of certain
finite projective planes* (1949). A Lean formalization for finite
projective planes is available at https://github.com/yooeonwoo/bruck-ryser-lean.
The argument here works directly with a rational Gram matrix and uses
row perturbations to obtain the conic obstruction.
-/

namespace LeapsInBounds.Proofs.CagePlaneSix

open Finset Matrix

private lemma cancel_square {q : ℕ} (hq : 0 < q) (a b c : ℕ) (hc : 0 < c)
    (h : q*c^2 = a^2+b^2) : ∃ a b : ℕ, q = a^2+b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp mod4
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  let : Fact p.Prime := ⟨prime⟩
  have hp' : p ∈ (q*c^2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime,dvd_mul_of_dvd_left dvd _,by positivity⟩
  have even := Nat.eq_sq_add_sq_iff.mp ⟨a,b,h⟩ p hp' mod4
  rw [Nat.padicValNat_def,Nat.multiplicity_mul (by omega) (by positivity),Nat.multiplicity_pow] at even
  rw [Nat.padicValNat_def]
  simpa [Nat.even_add] using even

private lemma two_squares_of_conic {q : ℕ} (hq : 0 < q) (s t : ℚ) (eq : 1+s^2 = (q : ℚ)*t^2) :
    ∃ a b : ℕ, q = a^2+b^2 := by
  have tn : t ≠ 0 := by intro h; rw [h] at eq; nlinarith [sq_nonneg s]
  let a : ℤ := (s.den : ℤ)*t.den
  let b : ℤ := s.num*t.den
  let c : ℤ := (s.den : ℤ)*t.num
  have cz : c ≠ 0 := mul_ne_zero (by exact_mod_cast s.den_ne_zero) (by simpa using tn)
  have heq : (q : ℤ)*c^2 = a^2+b^2 := by
    have d1 : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
    have d2 : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
    rw [←s.num_div_den,←t.num_div_den] at eq
    field_simp [d1,d2] at eq
    apply Int.cast_injective (α := ℚ)
    dsimp [a,b,c]; push_cast; linear_combination -eq
  apply cancel_square hq a.natAbs b.natAbs c.natAbs (Int.natAbs_pos.mpr cz)
  have hh : (q : ℤ)*(c.natAbs : ℤ)^2 = (a.natAbs : ℤ)^2+(b.natAbs : ℤ)^2 := by
    simpa [sq_abs] using heq
  exact_mod_cast hh

/-- Choose either sign in each prescribed row of a perturbation so as
to keep the determinant nonzero. -/
private lemma perturb {ι : Type*} [Fintype ι] [DecidableEq ι] (H Y : Matrix ι ι ℚ)
    (hd : H.det ≠ 0) (S : Finset ι) : ∃ M : Matrix ι ι ℚ, M.det ≠ 0 ∧
      (∀ i ∈ S, M i = H i+Y i ∨ M i = H i-Y i) ∧ (∀ i ∉ S, M i = H i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨H,hd,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,hm,inside,out⟩ := ih
    have row : M i = H i := out i hi
    have changeRow : ∃ v : ι → ℚ, (M.updateRow i v).det ≠ 0 ∧ (v = H i+Y i ∨ v = H i-Y i) := by
      by_cases good : (M.updateRow i (M i+Y i)).det ≠ 0
      · exact ⟨_,good,Or.inl (by rw [row])⟩
      · refine ⟨M i-Y i,?_,Or.inr (by rw [row])⟩
        intro bad
        rw [det_updateRow_add,updateRow_eq_self] at good
        rw [sub_eq_add_neg,det_updateRow_add,updateRow_eq_self,
          show -(Y i) = (-1 : ℚ) • Y i by simp,det_updateRow_smul] at bad
        push Not at good
        exact hm (by linarith)
    obtain ⟨v,hv,choice⟩ := changeRow
    refine ⟨M.updateRow i v,hv,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | ws
      · simpa only [updateRow_self] using choice
      · have wi : w ≠ i := fun h => hi (h ▸ ws)
        simpa [updateRow_ne wi] using inside w ws
    · intro w hw
      have wi : w ≠ i := by rintro rfl; simp at hw
      rw [updateRow_ne wi]; exact out w (fun h => hw (mem_insert_of_mem h))

private lemma quaternion_blocks {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (div4 : 4 ∣ Fintype.card ι) :
    ∃ H : Matrix ι ι ℚ, Hᵀ*H = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  obtain ⟨h,card⟩ := div4
  obtain ⟨a,b,c,d,norm⟩ := Nat.sum_four_squares q
  let A : ℚ := a
  let B : ℚ := b
  let C : ℚ := c
  let D : ℚ := d
  let quat : Matrix (Fin 4) (Fin 4) ℚ :=
    !![A,-B,-C,-D; B,A,-D,C; C,D,A,-B; D,-C,B,A]
  let F : Matrix (Fin 4 × Fin h) (Fin 4 × Fin h) ℚ := blockDiagonal fun _ => quat
  have norm' : A^2+B^2+C^2+D^2 = (q : ℚ) := by dsimp [A,B,C,D]; exact_mod_cast norm
  have sq : quatᵀ*quat = (q : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [quat,Matrix.mul_apply,Fin.sum_univ_succ] <;> linarith only [norm']
  have ff : Fᵀ*F = (q : ℚ) • (1 : Matrix (Fin 4 × Fin h) (Fin 4 × Fin h) ℚ) := by
    dsimp [F]; rw [blockDiagonal_transpose,←blockDiagonal_mul]
    simp only [sq]; rw [←blockDiagonal_one,←blockDiagonal_smul]; rfl
  let e : ι ≃ Fin 4 × Fin h := Fintype.equivOfCardEq (by simp [card])
  refine ⟨F.submatrix e e,?_⟩
  rw [transpose_submatrix,submatrix_mul_equiv _ _ e e e,ff]
  change (q : ℚ) • (1 : Matrix _ _ ℚ).submatrix e e = _
  rw [submatrix_one_equiv]

private lemma gram_norm {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℚ) (x : β → ℚ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((Mᵀ*M) *ᵥ x) := by
  rw [←mulVec_mulVec,dotProduct_transpose_mulVec]

/-- The Bruck–Ryser matrix criterion. If the dimension plus one is
divisible by four, the diagonal parameter of the rational incidence
Gram matrix must be a sum of two squares. -/
public theorem bruck_ryser {m q : ℕ} (hq : 0 < q) (div4 : 4 ∣ m+1)
    (C : Matrix (Fin m) (Fin m) ℚ)
    (gram : C*Cᵀ = (q : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ) + .of (fun _ _ => 1)) :
    ∃ a b : ℕ, q = a^2+b^2 := by
  classical
  let ι := Option (Fin m)
  obtain ⟨H,hh⟩ := quaternion_blocks (ι := ι) q (by simpa [ι] using div4)
  have hd : H.det ≠ 0 := by
    have d := congrArg Matrix.det hh
    rw [det_mul,det_transpose,det_smul,det_one,mul_one] at d
    intro z; rw [z,zero_mul] at d
    exact (by positivity : (q : ℚ)^Fintype.card ι ≠ 0) d.symm
  let Y : Matrix ι ι ℚ := .of fun i j => match i,j with
    | some a,some b => C b a
    | _,_ => 0
  let S : Finset ι := univ.erase none
  obtain ⟨M,hm,rows,extra⟩ := perturb H Y hd S
  let rhs : ι → ℚ := Pi.single none 1
  let x := M⁻¹ *ᵥ rhs
  have solve : M *ᵥ x = rhs := by
    change M *ᵥ M⁻¹ *ᵥ rhs = rhs
    rw [mulVec_mulVec,mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm),one_mulVec]
  let w : Fin m → ℚ := fun i => x (some i)
  have yrow (i : Fin m) : (Y *ᵥ x) (some i) = (Cᵀ *ᵥ w) i := by
    simp [ι,Y,w,mulVec,dotProduct,Fintype.sum_option]
  have first : (H *ᵥ x) none = 1 := by
    have h := congrFun solve none
    change M none ⬝ᵥ x = 1 at h
    rw [extra none (by simp [S])] at h
    exact h
  have point (i : Fin m) : (H *ᵥ x) (some i)^2 = (Cᵀ *ᵥ w) i^2 := by
    have h := congrFun solve (some i)
    change M (some i) ⬝ᵥ x = 0 at h
    rw [←yrow]
    change (H (some i) ⬝ᵥ x)^2 = (Y (some i) ⬝ᵥ x)^2
    rcases rows (some i) (by simp [S]) with plus | minus
    · rw [plus,add_dotProduct] at h; nlinarith [congrArg (·^2) (eq_neg_of_add_eq_zero_left h)]
    · rw [minus,sub_dotProduct] at h; rw [sub_eq_zero.mp h]
  have hnorm := gram_norm H x
  rw [hh,smul_mulVec,one_mulVec,dotProduct_smul] at hnorm
  change (∑ i : ι, (H *ᵥ x) i*(H *ᵥ x) i) = (q : ℚ) * (∑ i : ι, x i*x i) at hnorm
  simp only [ι,←sq,Fintype.sum_option,first,one_pow,point] at hnorm
  have cnorm := gram_norm Cᵀ w
  rw [transpose_transpose,gram,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul] at cnorm
  have rank_one : w ⬝ᵥ ((Matrix.of (fun _ _ : Fin m => (1 : ℚ))) *ᵥ w) = (∑ j, w j)^2 := by
    simp [dotProduct,mulVec,←sum_mul,pow_two]
  rw [rank_one] at cnorm
  change (∑ i, (Cᵀ *ᵥ w) i*(Cᵀ *ᵥ w) i) = (q : ℚ)*(∑ i,w i*w i) + _ at cnorm
  simp only [←sq] at cnorm
  change 1 + (∑ i, (Cᵀ *ᵥ w) i^2) = (q : ℚ)*(x none^2+∑ i, w i^2) at hnorm
  exact two_squares_of_conic hq (∑ j, w j) (x none) (by linarith)

/-- The order-six incidence obstruction. -/
public theorem no_plane_matrix (C : Matrix (Fin 43) (Fin 43) ℚ)
    (gram : C*Cᵀ = (6 : ℚ) • (1 : Matrix (Fin 43) (Fin 43) ℚ) + .of (fun _ _ => 1)) : False := by
  obtain ⟨a,b,h⟩ := bruck_ryser (q := 6) (by decide) (by decide) C gram
  have ha : a ≤ 2 := by nlinarith
  have hb : b ≤ 2 := by nlinarith
  interval_cases a <;> interval_cases b <;> contradiction

end LeapsInBounds.Proofs.CagePlaneSix
