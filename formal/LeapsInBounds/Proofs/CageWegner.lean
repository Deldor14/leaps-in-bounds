module

public import LeapsInBounds.Proofs.CageMooreDiameter
public import LeapsInBounds.Proofs.CageOutlierCycles
public import LeapsInBounds.Proofs.CageWegnerSpectrum
import LeapsInBounds.Proofs.DegreeDiameterFiveTwo
import all LeapsInBounds.Proofs.CageRobertson
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

/-!
# The (5,5)-cage has order 30

At order 28 each vertex has two vertices outside its radius-two ball.
Their adjacency matrix gives a quadratic equation for a rational
shift of the original adjacency matrix. The cyclotomic norm obstruction
pairs all nonexceptional eigenvalues with their negatives.
-/

namespace LeapsInBounds.Proofs.CageWegner

open Finset Matrix SimpleGraph Polynomial
open scoped IntermediateField

private abbrev Mat (R : Type*) := Matrix (Fin 28) (Fin 28) R

private lemma adj_sum {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (i : Fin n) :
    ∑ j,H.adjMatrix ℕ i j = H.degree i := by
  let J : Matrix (Fin n) (Fin n) ℕ := .of fun _ _ => 1
  calc _ = (H.adjMatrix ℕ * J) i i := by simp only [J,Matrix.mul_apply,of_apply,mul_one]
       _ = H.degree i := by rw [H.adjMatrix_mul_apply]; simp [J]

private lemma outliers (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (reg : ∀ i,G.degree i=5) (girth : G.egirth=5) :
    ∃ (H : SimpleGraph (Fin 28)) (_ : DecidableRel H.Adj), (∀ i,H.degree i=2) ∧
      ∃ T : Mat ℚ, T^2 = (17 : ℚ) • (1 : Mat ℚ) - (4 : ℚ) • H.adjMatrix ℚ ∧
        (T^3-(9 : ℚ) • T).trace=224 := by
  classical
  let Q := CageRobertson.Q G 4
  have zero (i : Fin 28) : Q i i=0 := by
    change 4*(1 : Mat ℕ) i i+1-((G.adjMatrix ℕ ^ 2) i i+G.adjMatrix ℕ i i)=0
    rw [pow_two,G.adjMatrix_mul_self_apply_self,reg]; simp
  have bit (i j : Fin 28) : Q i j≤1 := by
    by_cases h : i=j
    · subst j; rw [zero]; decide
    · simp [Q,CageRobertson.Q,Matrix.one_apply,h]
  let H : SimpleGraph (Fin 28) :=
    { Adj := fun i j => Q i j=1
      symm := ⟨fun i j e => (CageRobertson.symmetric G 4 j i).trans e⟩
      loopless := ⟨fun i e => by rw [zero] at e; contradiction⟩ }
  have eQ : H.adjMatrix ℕ=Q := by
    ext i j; simp only [adjMatrix_apply,H]
    have := bit i j
    split_ifs <;> omega
  have hr (i : Fin 28) : H.degree i=2 := by
    have row := CageRobertson.rows G (a := 4) reg girth i
    change ∑ j,Q i j=2 at row
    rw [←adj_sum H i,eQ]; exact row
  have disjoint {i j : Fin 28} (e : G.Adj i j) : ¬ H.Adj i j := by
    change Q i j ≠ 1
    simp [Q,CageRobertson.Q,Matrix.one_apply,e.ne,CageRobertson.A,adjMatrix_apply,e]
  let A := G.adjMatrix ℚ
  let E := H.adjMatrix ℚ
  let J : Mat ℚ := .of fun _ _ => 1
  let T := (2 : ℚ) • A+1-(2/7 : ℚ) • J
  have idN := congrArg (Nat.castRingHom ℚ).mapMatrix (CageRobertson.identity G (a := 4) reg girth)
  have id : A^2+A+E = (4 : ℚ) • (1 : Mat ℚ)+J := by
    change (Nat.castRingHom ℚ).mapMatrix (G.adjMatrix ℕ ^ 2 + G.adjMatrix ℕ + Q) =
      (Nat.castRingHom ℚ).mapMatrix (4 • (1 : Mat ℕ)+CageRobertson.J) at idN
    rw [←eQ] at idN
    let cast := Nat.castRingHom ℚ
    have mapped (K : SimpleGraph (Fin 28)) [DecidableRel K.Adj] :
        cast.mapMatrix (K.adjMatrix ℕ) = K.adjMatrix ℚ := by
      ext i j; change cast (if K.Adj i j then 1 else 0) = if K.Adj i j then 1 else 0
      split <;> simp
    change cast.mapMatrix _ = cast.mapMatrix _ at idN
    rw [map_add,map_add,map_pow,mapped,mapped,map_add,map_nsmul,map_one] at idN
    have castJ : cast.mapMatrix (CageRobertson.J : Mat ℕ) = J := by
      ext i j; exact cast.map_one
    rw [castJ] at idN; convert idN using 1
  have aj : A*J=(5 : ℚ) • J := by ext i j; simp [A,J,reg]
  have jt : Jᵀ=J := rfl
  have ja : J*A=(5 : ℚ) • J := by
    have at' : Aᵀ=A := G.isSymm_adjMatrix.eq
    simpa only [Matrix.transpose_mul,Matrix.transpose_smul,jt,at'] using congrArg Matrix.transpose aj
  have jj : J*J=(28 : ℚ) • J := by ext i j; simp [J,Matrix.mul_apply]
  have je : J*E=(2 : ℚ) • J := by
    have ej : E*J=(2 : ℚ) • J := by ext i j; simp [E,J,hr]
    have et : Eᵀ=E := H.isSymm_adjMatrix.eq
    simpa only [Matrix.transpose_mul,Matrix.transpose_smul,jt,et] using congrArg Matrix.transpose ej
  have sq : T^2=(17 : ℚ) • (1 : Mat ℚ)-(4 : ℚ) • E := by
    have pair : A*A=(4 : ℚ) • (1 : Mat ℚ)+J-A-E := by rw [←id,pow_two]; abel
    simp only [T,pow_two,add_mul,mul_add,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one,smul_smul,aj,ja,jj,pair,smul_add,smul_sub]
    module
  have prod : T^3-(9 : ℚ) • T = (16 : ℚ) • A + (8 : ℚ) • (1 : Mat ℚ) -
        (8 : ℚ) • (A*E) - (4 : ℚ) • E := by
    rw [show (3 : ℕ)=1+2 by decide,pow_add,pow_one,sq]
    simp only [T,add_mul,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,
      mul_one,one_mul,je,smul_smul,smul_add,smul_sub]
    module
  have no : (A*E).trace=0 := by
    apply Finset.sum_eq_zero
    intro i _
    change (A*E) i i=0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : G.Adj i j
    · have h : ¬ H.Adj j i := fun h => disjoint e h.symm
      simp [A,E,adjMatrix_apply,e,h]
    · simp [A,adjMatrix_apply,e]
  refine ⟨H,inferInstance,hr,T,sq,?_⟩
  rw [prod]
  norm_num [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,no,A,E]

private lemma count_odd (p : ℚ[X]) {x : ℂ} (int : IsIntegral ℚ x) (h : IsConjRoot ℚ x (-x)) :
    (p.map (algebraMap ℚ ℂ)).roots.count (x^3-9*x) =
      (p.map (algebraMap ℚ ℂ)).roots.count (-(x^3-9*x)) := by
  classical
  let e := minpoly.algEquiv int.isAlgebraic h
  let i := (IntermediateField.adjoin ℚ {x}).val
  let j := (IntermediateField.adjoin ℚ {-x}).val.comp e.toAlgHom
  let u := IntermediateField.AdjoinSimple.gen ℚ x
  have coef (f : ℚ⟮x⟯ →ₐ[ℚ] ℂ) (v : ℚ⟮x⟯) :
      rootMultiplicity v (p.map (algebraMap ℚ ℚ⟮x⟯)) =
        rootMultiplicity (f v) (p.map (algebraMap ℚ ℂ)) := by
    have comp : f.toRingHom.comp (algebraMap ℚ ℚ⟮x⟯) = algebraMap ℚ ℂ := RingHom.ext f.commutes
    have hh := eq_rootMultiplicity_map (p := p.map (algebraMap ℚ ℚ⟮x⟯)) (f := f.toRingHom) f.injective v
    rw [Polynomial.map_map,comp] at hh
    convert hh using 1
  have ex : j u = -x := congrArg (fun w : ℚ⟮-x⟯ => (w : ℂ)) (minpoly.algEquiv_apply int.isAlgebraic h)
  have ix : i u = x := rfl
  have eq := (coef i (u^3-9*u)).symm.trans (coef j (u^3-9*u))
  simp only [map_sub,map_mul,map_pow,map_ofNat,ix,ex] at eq
  rw [count_roots,count_roots,eq]; congr 1; ring

private lemma sum_paired (R : Multiset ℂ)
    (pair : ∀ x∈R, x≠80 → x≠-80 → R.count x=R.count (-x)) :
    ∃ k : ℤ, R.sum=(k : ℂ)*80 := by
  classical
  let U := R.filter (fun x => x≠80)
  let S := U.filter (fun x => x≠-80)
  have both (x : ℂ) : S.count x=S.count (-x) := by
    by_cases plus : x=80
    · subst x; norm_num [S,U,Multiset.count_filter]
    by_cases minus : x = -80
    · subst x; norm_num [S,U,Multiset.count_filter]
    have np : -x≠80 := by intro h; apply minus; linear_combination -h
    have nm : -x≠-80 := by intro h; apply plus; linear_combination -h
    change (U.filter _).count x=(U.filter _).count (-x)
    rw [Multiset.count_filter_of_pos (p := fun v : ℂ => v≠-80) minus,Multiset.count_filter_of_pos (p := fun v : ℂ => v≠-80) nm]
    change (R.filter _).count x=(R.filter _).count (-x)
    rw [Multiset.count_filter_of_pos (p := fun v : ℂ => v≠80) plus,Multiset.count_filter_of_pos (p := fun v : ℂ => v≠80) np]
    by_cases hx : x∈R
    · exact pair x hx plus minus
    by_cases hn : -x∈R
    · simpa using (pair (-x) hn np nm).symm
    · simp [Multiset.count_eq_zero.mpr hx,Multiset.count_eq_zero.mpr hn]
  have sym : S.map Neg.neg=S := by
    ext x
    have eq := Multiset.count_map_eq_count' (fun y : ℂ => -y) S neg_injective (-x)
    simpa using eq.trans (both x).symm
  have zero : S.sum=0 := by
    have eq := congrArg Multiset.sum sym
    rw [Multiset.sum_map_neg'] at eq
    linear_combination -eq/2
  have split := congrArg Multiset.sum (Multiset.filter_add_not (fun x : ℂ => x=80) R)
  have split' := congrArg Multiset.sum (Multiset.filter_add_not (fun x : ℂ => x=(-80)) U)
  rw [Multiset.sum_add,Multiset.filter_eq',Multiset.sum_replicate] at split split'
  change _+U.sum=R.sum at split
  change _+S.sum=U.sum at split'
  refine ⟨(R.count 80 : ℤ)-(U.count (-80) : ℤ),?_⟩
  rw [←split,←split',zero]
  push_cast; simp only [nsmul_eq_mul]; ring

private lemma spectral_contradiction (H : SimpleGraph (Fin 28)) [DecidableRel H.Adj]
    (reg : ∀ i,H.degree i=2) (T : Mat ℚ)
    (sq : T^2 = (17 : ℚ) • (1 : Mat ℚ) - (4 : ℚ) • H.adjMatrix ℚ)
    (trace : (T^3-(9 : ℚ) • T).trace=224) : False := by
  classical
  let e := algebraMap ℚ ℂ
  let U := e.mapMatrix T
  let B := T^3-(9 : ℚ) • T
  let C := e.mapMatrix B
  let p : ℂ[X] := X^3-(9 : ℂ) • X
  have sm (a : ℚ) (M : Mat ℚ) : e.mapMatrix (a • M) = e a • e.mapMatrix M := by
    ext i j; exact e.map_mul a (M i j)
  have he : e.mapMatrix (H.adjMatrix ℚ) = H.adjMatrix ℂ := by
    ext i j; change e (if H.Adj i j then 1 else 0) = if H.Adj i j then 1 else 0
    split <;> simp
  have sqC : U^2=(17 : ℂ) • (1 : Mat ℂ)-(4 : ℂ) • H.adjMatrix ℂ := by
    have hh := congrArg e.mapMatrix sq
    simpa only [map_pow,map_sub,sm,map_one,map_ofNat,he] using hh
  have bc : aeval U p=C := by
    simp only [p,C,B,U,map_sub,map_pow,map_smul,aeval_X,sm,map_ofNat]
  have cp : C.charpoly=B.charpoly.map e := Matrix.charpoly_map _ _
  let R := (B.charpoly.map e).roots
  have pair (v : ℂ) (hv : v∈R) (plus : v≠80) (minus : v≠-80) :
      R.count v=R.count (-v) := by
    by_cases zero : v=0
    · simp [zero]
    have root : C.charpoly.IsRoot v := (mem_roots C.charpoly_monic.ne_zero).mp (cp ▸ hv)
    have mem := C.mem_spectrum_of_isRoot_charpoly root
    rw [←bc,spectrum.map_polynomial_aeval_of_degree_pos U p (by
      apply natDegree_pos_iff_degree_pos.mp
      have degree : p.natDegree=3 := by
        dsimp [p]; compute_degree!
        norm_num [Polynomial.coeff_X]
      omega)] at mem
    obtain ⟨x,hx,eq⟩ := mem
    have val : x^3-9*x=v := by simpa [p,smul_eq_mul] using eq
    have xr := U.mem_spectrum_iff_isRoot_charpoly.mp hx
    have int : IsIntegral ℚ x := by
      refine ⟨T.charpoly,T.charpoly_monic,?_⟩
      have root' : (T.charpoly.map e).eval x=0 := (Matrix.charpoly_map T e ▸ xr).eq_zero
      simpa only [Polynomial.eval_map,aeval_def] using root'
    have det := xr.eq_zero
    rw [Matrix.eval_charpoly] at det
    obtain ⟨f,nf,eig⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
    have scalar : Matrix.scalar (Fin 28) x = x • (1 : Mat ℂ) := by
      rw [Matrix.scalar_apply]; ext i j; by_cases eq : i=j <;> simp [eq]
    rw [scalar,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at eig
    let μ := (17-x^2)/4
    have adj : H.adjMatrix ℂ *ᵥ f=μ • f := by
      have hh := congrArg (fun M : Mat ℂ => M *ᵥ f) sqC
      simp only [pow_two,←mulVec_mulVec,←eig,mulVec_smul,sub_mulVec,smul_mulVec,one_mulVec] at hh
      funext i
      have hi := congrFun hh i
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at hi ⊢
      dsimp [μ]; linear_combination hi/4
    have npos : μ≠2 := by
      intro mu
      have h : x^2=(3 : ℂ)^2 := by dsimp [μ] at mu; linear_combination -4*mu
      apply zero; rw [←val]; linear_combination x*h
    have nneg : μ≠-2 := by
      intro mu
      have h : x^2=(5 : ℂ)^2 := by dsimp [μ] at mu; linear_combination -4*mu
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hx | hx
      · apply plus; rw [←val,hx]; norm_num
      · apply minus; rw [←val,hx]; norm_num
    obtain ⟨m,z,hm,lim,hz,mu⟩ := CageOutlierCycles.eigenvalue H reg npos nneg f nf adj
    have disc : x^2=17-4*(z+z⁻¹) := by rw [←mu]; dsimp [μ]; ring
    have conjugate := CageWegnerSpectrum.opposite_conjugate hm lim hz int disc
    exact val ▸ count_odd B.charpoly int conjugate
  obtain ⟨k,hk⟩ := sum_paired R pair
  have tr : C.trace=(224 : ℂ) := by
    change (B.map e).trace = _
    rw [←AddMonoidHom.map_trace,trace]; norm_num
  have total := C.trace_eq_sum_roots_charpoly
  rw [cp,tr] at total
  change (224 : ℂ)=R.sum at total
  have impossible : (224 : ℤ)=k*80 := by exact_mod_cast total.trans hk
  omega

/-- Wegner's lower bound, attained by the checked thirty-vertex graph. -/
public theorem lower : Cage.LowerBound 5 5 30 := by
  apply CageMooreDiameter.round_odd (by decide : Odd 5) (by decide : Odd 29)
  intro n hn G spec
  have base : Cage.LowerBound 5 5 28 :=
    CageMooreDiameter.round_odd (by decide : Odd 5) (by decide : Odd 27)
    (CageMooreDiameter.lower_of_diameter (k := 2) (m := 26) (by decide) DegreeDiameterFiveTwo.upper (by decide))
  by_cases small : n<28
  · exact base n small G spec
  obtain rfl : n=28 := by omega
  classical
  have reg (i : Fin 28) : G.degree i=5 := by
    rw [←spec.1 i,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  obtain ⟨H,dec,degree,T,sq,tr⟩ := outliers G reg spec.2
  exact spectral_contradiction H degree T sq tr

end LeapsInBounds.Proofs.CageWegner
