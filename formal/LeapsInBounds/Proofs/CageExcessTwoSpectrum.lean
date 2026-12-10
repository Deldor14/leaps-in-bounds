module

public import LeapsInBounds.Proofs.CageEvenTwoTrace
import all LeapsInBounds.Proofs.CageEvenTwo
import all LeapsInBounds.Proofs.CageEvenExcess
import LeapsInBounds.Proofs.CageMooreDiameter
import LeapsInBounds.Proofs.DegreeDiameterDamerellSpectral
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# The two antipodal spectra of a girth-ten graph

On the two eigenspaces of the antipodal involution, the squared adjacency
operator satisfies two different quadratics away from the principal
eigenvalue. Their discriminants differ by eight. The projected first
traces force each discriminant to be a square, which is impossible.
-/

namespace LeapsInBounds.Proofs.CageExcessTwoSpectrum

open Finset Matrix Polynomial SimpleGraph
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private lemma square_of_negative_trace {n D top : ℕ} {t : ℤ} {T : Mat n}
    (sym : T.IsHermitian) (tr : T.trace = t) (neg : t < 0)
    (ann : aeval T ((X-C (top : ℝ)) * (X^2-C (4*(D : ℝ))) * X) = 0) : IsSquare D := by
  by_contra nonsquare
  have irr := irrational_sqrt_natCast_iff.mpr nonsquare
  have root := Real.sq_sqrt (show (0 : ℝ) ≤ D by positivity)
  have terms (i : Fin n) : ∃ m : ℕ, ∃ z : ℤ, sym.eigenvalues i =
      (m : ℝ)*(top : ℝ)+(z : ℝ)*Real.sqrt D := by
    have eq := DegreeDiameterDamerell.eval_eigenvalue_eq_zero sym ann i
    simp only [eval_sub,eval_mul,eval_pow,eval_C,eval_X] at eq
    rcases mul_eq_zero.mp eq with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨1,0,by simpa using sub_eq_zero.mp h⟩
      · let x := sym.eigenvalues i
        have fac : (x-2*Real.sqrt D)*(x+2*Real.sqrt D) = 0 := by
          change x^2-4*(D : ℝ) = 0 at h; nlinarith
        rcases mul_eq_zero.mp fac with hp | hm
        · exact ⟨0,2,by change x = _; push_cast; linarith⟩
        · exact ⟨0,-2,by change x = _; push_cast; linarith⟩
    · exact ⟨0,0,by simpa using h⟩
  choose m z hz using terms
  let M := ∑ i, m i
  let Z := ∑ i, z i
  have sum := sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun i _ => hz i
  have trace_sum : T.trace = ∑ i, sym.eigenvalues i := sym.trace_eq_sum_eigenvalues
  rw [←trace_sum,tr] at sum
  simp only [sum_add_distrib,←sum_mul] at sum
  have eq : ((t-(M : ℤ)*top : ℤ) : ℝ) = (Z : ℝ)*Real.sqrt D := by
    push_cast; simpa [M,Z] using (sub_eq_of_eq_add' sum)
  have zero : Z = 0 := by
    by_contra nz
    apply irr
    refine ⟨(t-(M : ℤ)*(top : ℤ) : ℚ)/Z,?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast nz)).mpr
    push_cast at eq
    linarith [mul_comm (Z : ℝ) (Real.sqrt D)]
  rw [zero,Int.cast_zero,zero_mul] at eq
  have eint : t-(M : ℤ)*top = 0 := by exact_mod_cast eq
  have pos := mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg top)
  omega

private lemma projected_ann {n : ℕ} (U E C Q : Mat n) (s delta L : ℝ)
    (ue : U*E = E*U) (ec : E*C = C*E) (uc : U*C = L • C)
    (ee : E*E = (2 : ℝ) • E) (qe : Q*E = s • E)
    (uu : U^2 = (4 : ℝ) • (C-Q)+(delta+4*s) • (1 : Mat n)) :
    let T := U*E
    (T-(2*L) • (1 : Mat n)) * (T^2-(4*delta) • (1 : Mat n)) * T = 0 := by
  let T := U*E
  have te : T*E = (2 : ℝ) • T := by
    change U*E*E = _; rw [mul_assoc,ee,Matrix.mul_smul]
  have sq : T^2 = (8 : ℝ) • (C*E) + (2*delta) • E := by
    change (U*E)^2 = _
    have shuffle : U*E*(U*E) = U^2*(E*E) := by
      rw [pow_two,mul_assoc U E (U*E),←mul_assoc E U E,←ue]; simp only [mul_assoc]
    rw [pow_two,shuffle,ee,Matrix.mul_smul,uu,add_mul,Matrix.smul_mul,sub_mul,qe,
      Matrix.smul_mul,one_mul]
    module
  have tce : T*(C*E) = (2*L) • (C*E) := by
    change U*E*(C*E) = _
    calc
      _ = U*(E*C)*E := by simp only [mul_assoc]
      _ = (U*C)*(E*E) := by rw [ec]; simp only [mul_assoc]
      _ = _ := by rw [uc,ee,Matrix.smul_mul,Matrix.mul_smul,smul_smul]; module
  have cube : (T^2-(4*delta) • (1 : Mat n))*T = (16*L) • (C*E) := by
    calc
      _ = T*(T^2-(4*delta) • (1 : Mat n)) := by
        rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]; noncomm_ring
      _ = _ := by
        rw [sq,mul_sub,mul_add,Matrix.mul_smul,tce,Matrix.mul_smul,te,Matrix.mul_smul,mul_one]
        module
  change (T-_)*(T^2-_)*T = _
  rw [mul_assoc,cube,Matrix.mul_smul,sub_mul,tce,Matrix.smul_mul,one_mul,sub_self,smul_zero]

private lemma sign_square {n q : ℕ} (hq : 3 ≤ q) (hn : 0 < n)
    (B Q C : Mat n) (bh : B.IsHermitian) (qh : Q.IsHermitian) (ch : C.IsHermitian)
    (bf : B^2 - (3*(q : ℝ)) • B + ((q : ℝ)^2) • (1 : Mat n) = C-Q)
    (qq : Q^2 = 1) (qc : Q*C = C) (cq : C*Q = C)
    (bc : B*C = (((q : ℝ)+1)^2) • C) (tb : B.trace = ((q : ℝ)+1)*n)
    (tq : Q.trace = 0) (tqb : (Q*B).trace = 0)
    {s : ℝ} (sign : s = 1 ∨ s = -1) (D : ℕ) (dval : (D : ℝ) = 5*(q : ℝ)^2-4*s) :
    IsSquare D := by
  let U := (2 : ℝ) • B - (3*(q : ℝ)) • (1 : Mat n)
  let E := (1 : Mat n)+s • Q
  let T := U*E
  let L : ℕ := 2*(q+1)^2-3*q
  have le : 3*q ≤ 2*(q+1)^2 := by nlinarith [sq_nonneg (q : ℤ)]
  have lc : (L : ℝ) = 2*((q : ℝ)+1)^2-3*q := by simp [L,Nat.cast_sub le]
  have cb : C*B = (((q : ℝ)+1)^2) • C := by
    have := congrArg Matrix.conjTranspose bc
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,star_trivial,bh.eq,ch.eq] using this
  have qb : Q*B = B*Q := by
    have ea := congrArg (·*B) bf
    have eb := congrArg (B*·) bf
    simp only [sub_mul,add_mul,mul_sub,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,bc,cb] at ea eb
    rw [show B^2*B = B*B^2 by noncomm_ring] at ea
    exact sub_right_inj.mp (ea.symm.trans eb)
  have ue : U*E = E*U := by
    dsimp [U,E]
    simp only [mul_add,mul_sub,sub_mul,add_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,qb]
    module
  have ec : E*C = C*E := by simp [E,add_mul,mul_add,qc,cq]
  have uc : U*C = (L : ℝ) • C := by
    rw [lc]; dsimp [U]; simp only [sub_mul,Matrix.smul_mul,bc,one_mul]; module
  have ee : E*E = (2 : ℝ) • E := by
    dsimp [E]
    rcases sign with h | h <;> rw [h] <;> simp [mul_add,add_mul,←pow_two Q,qq] <;> module
  have qe : Q*E = s • E := by
    dsimp [E]; rcases sign with h | h <;> rw [h] <;> simp [mul_add,←pow_two Q,qq] <;> abel
  have uu : U^2 = (4 : ℝ) • (C-Q) + ((D : ℝ)+4*s) • (1 : Mat n) := by
    rw [←bf,dval,pow_two U]; dsimp [U]
    simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,←pow_two B]
    module
  have sym : T.IsHermitian := by
    have uh : U.IsHermitian := (bh.smul (k := (2 : ℝ)) (by simp [IsSelfAdjoint])).sub
      (isHermitian_one.smul (k := 3*(q : ℝ)) (by simp [IsSelfAdjoint]))
    have eh : E.IsHermitian := isHermitian_one.add (qh.smul (k := s) (by simp [IsSelfAdjoint]))
    change (U*E)ᴴ = U*E
    rw [Matrix.conjTranspose_mul,uh.eq,eh.eq,←ue]
  let t : ℤ := (2-(q : ℤ))*n
  have tr : T.trace = (t : ℝ) := by
    have tqb' : (B*Q).trace = 0 := by rw [←qb,tqb]
    dsimp [T,U,E,t]; push_cast
    simp only [mul_add,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,
      trace_add,trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,tb,tq,tqb']
    ring
  have neg : t < 0 := mul_neg_of_neg_of_pos (by change 2-(q : ℤ) < 0; omega) (by exact_mod_cast hn)
  apply square_of_negative_trace (top := 2*L) sym tr neg
  have ann := projected_ann U E C Q s D L ue ec uc ee qe uu
  rw [map_mul,map_mul,map_sub,map_sub,map_pow,aeval_X,aeval_C,aeval_C]
  simpa only [Algebra.algebraMap_eq_smul_one,Nat.cast_mul,Nat.cast_ofNat] using ann

/-- The girth-ten case of the Biggs–Ito excess-two obstruction for all
regular degrees at least four. -/
public theorem no_excess_two {q n : ℕ} (hq : 3 ≤ q)
    (ord : n = 2*(1+q*∑ j ∈ range 4, q^j)+2) (G : SimpleGraph (Fin n))
    (spec : Cage.IsRegularOfGirth G (q+1) 10) : False := by
  classical
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have reg (i : Fin n) : G.degree i = q+1 := by
    rw [←spec.1 i,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  have girth : G.egirth = 10 := spec.2
  have large : 2 ≤ ∑ j ∈ range 4, q^j := by simp [sum_range_succ]; omega
  have small : n < 2*(1+(q+1)*∑ j ∈ range 4, q^j) := by
    rw [ord,add_mul,one_mul]; omega
  have conn := CageEvenExcess.connected G (d := q) (k := 4) (by decide) reg girth small
  let B := (G.adjMatrix ℝ)^2
  let Q := CageEvenTwo.P (R := ℝ) G
  let C := CageEvenTwo.K (R := ℝ) G
  have bh : B.IsHermitian := (G.isHermitian_adjMatrix ℝ).pow 2
  have qh : Q.IsHermitian := by
    apply IsHermitian.ext; intro i j
    simp [Q,CageEvenTwo.P,CageEvenTwo.D,dist_comm (u := j) (v := i)]
  have ch : C.IsHermitian := by
    apply IsHermitian.ext; intro i j
    simp [C,CageEvenTwo.K,dist_comm (u := j) (v := i)]
  obtain ⟨bf,tb⟩ := CageEvenTwo.distance_eq_general (R := ℝ) G hq conn reg girth ord
  obtain ⟨qq,qc,cq,bc,tq,tqb⟩ := CageEvenTwo.antipode_eqs (R := ℝ) G hq conn reg girth ord
  rw [Nat.cast_add_one] at tb bc
  have test (s : ℝ) := sign_square hq hn B Q C bh qh ch bf qq qc cq bc tb tq tqb (s := s)
  have ge : 4 ≤ 5*q^2 := by nlinarith
  obtain ⟨a,ha⟩ := test (s := -1) (Or.inr rfl) (5*q^2+4) (by push_cast; ring)
  obtain ⟨b,hb⟩ := test (s := 1) (Or.inl rfl) (5*q^2-4) (by rw [Nat.cast_sub ge]; push_cast; ring)
  have diff : a*a = b*b+8 := by omega
  have lt : b < a := by
    by_contra! h
    have := Nat.mul_self_le_mul_self h
    omega
  have big : 4 ≤ b := by
    by_contra! h
    have := Nat.mul_self_le_mul_self (show b ≤ 3 by omega)
    nlinarith
  have gap := Nat.mul_self_le_mul_self (show b+1 ≤ a by omega)
  nlinarith

/-- This attains the published lower bound for seven-regular cages of girth ten. -/
public theorem lower_seven_ten : Cage.LowerBound 7 10 3114 := by
  apply CageMooreDiameter.round_odd (by decide : Odd 7) (by decide : Odd 3113)
  apply CageEvenTwoTrace.lower_of_excess_two (q := 6) (by decide)
  exact no_excess_two (by decide)

end LeapsInBounds.Proofs.CageExcessTwoSpectrum
