module

public import LeapsInBounds.Proofs.DegreeDiameterMooreWalkTrace
import LeapsInBounds.Proofs.DegreeDiameterDamerell
import LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import LeapsInBounds.Proofs.DegreeDiameterDamerellSpectral
import all LeapsInBounds.Proofs.DegreeDiameterMoorePoly
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic

/-!
# Moore graphs of diameter four

The four nonprincipal roots occur in two opposite-sign pairs whose
sums are both negative and total minus one. At least one root is
nonintegral. The multiplicity formula would give it a rational
quadratic equation with linear coefficient strictly between minus one
and zero, contradicting Gauss's lemma.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterMooreQuartic

open Polynomial Matrix SimpleGraph Finset DegreeDiameterDamerell

private def quart {R : Type*} [CommRing R] (q x : R) : R :=
  x^4+x^3-3*q*x^2-2*q*x+q^2

private noncomputable def F {R : Type*} [CommRing R] (q : R) : R[X] :=
  X^4+X^3-C (3*q)*X^2-C (2*q)*X+C (q^2)

private lemma eval_F {R : Type*} [CommRing R] (q x : R) : (F q).eval x = quart q x := by
  simp [F,quart]

private lemma cross {q a b : ℝ} (hab : a < b) (h : quart q a * quart q b < 0) :
    ∃ x ∈ Set.Ioo a b, quart q x = 0 := by
  simpa only [eval_F] using exists_root_between (F q) hab (by simpa only [eval_F] using h)

/-- The third divided difference of a monic quartic is determined by its
cubic coefficient. -/
private lemma root_sum {q a b c d : ℝ} (ab : a < b) (bc : b < c) (cd : c < d)
    (ha : quart q a = 0) (hb : quart q b = 0) (hc : quart q c = 0) (hd : quart q d = 0) :
    a+b+c+d = -1 := by
  let g (x y : ℝ) := x^3+x^2*y+x*y^2+y^3 + x^2+x*y+y^2 - 3*q*(x+y)-2*q
  let h (x y z : ℝ) := x^2+y^2+z^2+x*y+x*z+y*z+x+y+z-3*q
  have pair {x y : ℝ} (ne : x ≠ y) (hx : quart q x = 0) (hy : quart q y = 0) : g x y = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*g x y = 0 by
      dsimp [g]; unfold quart at hx hy; linear_combination hx-hy)).resolve_left (sub_ne_zero.mpr ne)
  have tri {x y z : ℝ} (ne : x ≠ z) (hxy : g x y = 0) (hyz : g y z = 0) : h x y z = 0 := by
    apply (mul_eq_zero.mp (show (x-z)*h x y z = 0 by
      dsimp [h]; dsimp [g] at hxy hyz; linear_combination hxy-hyz)).resolve_left (sub_ne_zero.mpr ne)
  have abc := tri (ab.trans bc).ne (pair ab.ne ha hb) (pair bc.ne hb hc)
  have bcd := tri (bc.trans cd).ne (pair bc.ne hb hc) (pair cd.ne hc hd)
  have last : (a-d)*(a+b+c+d+1) = 0 := by dsimp [h] at abc bcd; linear_combination abc-bcd
  linarith [(mul_eq_zero.mp last).resolve_left (sub_ne_zero.mpr ((ab.trans bc).trans cd).ne)]

private lemma noninteger_root {q : ℝ} (hq : 2 ≤ q) :
    ∃ x : ℝ, quart q x = 0 ∧ x^2 < 4*q ∧ ¬ ∃ z : ℤ, x = z := by
  let u := Real.sqrt (2*q)
  let v := 2*Real.sqrt q
  have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv : 0 < v := by dsimp [v]; positivity
  have u2 : u^2 = 2*q := Real.sq_sqrt (by linarith)
  have v2 : v^2 = 4*q := by dsimp [v]; rw [mul_pow,Real.sq_sqrt (by linarith)]; ring
  have uv : u < v := by nlinarith
  have atU : quart q u = -q^2 := by unfold quart; linear_combination (u^2+u-q)*u2
  have atNU : quart q (-u) = -q^2 := by unfold quart; linear_combination (u^2-u-q)*u2
  have atV : 0 < quart q v := by
    have eq : quart q v = 5*q^2+2*q*v := by unfold quart; linear_combination (v^2+v+q)*v2
    rw [eq]; positivity
  have atNV : 0 < quart q (-v) := by
    have eq : quart q (-v) = 5*q^2-2*q*v := by unfold quart; linear_combination (v^2-v+q)*v2
    rw [eq]
    have lt : v < 2*q := by nlinarith [sq_nonneg (v-q),sq_nonneg (q-1)]
    nlinarith [mul_pos (by linarith : 0 < q) (sub_pos.mpr lt)]
  have at0 : quart q 0 = q^2 := by simp [quart]
  obtain ⟨c,⟨c0,cu⟩,hc⟩ := cross hu (by rw [at0,atU]; nlinarith [sq_pos_of_pos (by positivity : 0 < q^2)])
  obtain ⟨d,⟨ud,dv⟩,hd⟩ := cross uv (by rw [atU]; exact mul_neg_of_neg_of_pos (by nlinarith) atV)
  have reflect (x : ℝ) : quart q (-x) = quart q x-2*x*(x^2-2*q) := by unfold quart; ring
  have nc : 0 < quart q (-c) := by
    rw [reflect,hc,zero_sub]; exact neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) (by nlinarith))
  have nd : quart q (-d) < 0 := by
    rw [reflect,hd,zero_sub]; exact neg_lt_zero.mpr (mul_pos (by linarith) (by nlinarith))
  obtain ⟨b,⟨bu,bc⟩,hb⟩ := cross (neg_lt_neg cu) (by rw [atNU]; exact mul_neg_of_neg_of_pos (by nlinarith) nc)
  obtain ⟨a,⟨av,ad⟩,ha⟩ := cross (neg_lt_neg dv) (mul_neg_of_pos_of_neg atNV nd)
  have sum := root_sum (by linarith : a < b) (by linarith : b < c) (by linarith : c < d) ha hb hc hd
  by_contra! h
  have small {x : ℝ} (lo : -v < x) (hi : x < v) : x^2 < 4*q := by
    nlinarith [mul_pos (sub_pos.mpr hi) (by linarith : 0 < v+x)]
  obtain ⟨za,rfl⟩ := h a ha (small av (by linarith))
  obtain ⟨zb,rfl⟩ := h b hb (small (by linarith) (by linarith))
  obtain ⟨zc,rfl⟩ := h c hc (small (by linarith) (by linarith))
  obtain ⟨zd,rfl⟩ := h d hd (small (by linarith) dv)
  have h1 : za+zd < 0 := by exact_mod_cast (show (za : ℝ)+zd < 0 by linarith)
  have h2 : zb+zc < 0 := by exact_mod_cast (show (zb : ℝ)+zc < 0 by linarith)
  have hs : za+zb+zc+zd = -1 := by exact_mod_cast sum
  omega

private lemma quadratic_obstruction {q : ℕ} {x : ℝ} (hx : quart (q : ℝ) x = 0)
    (hi : ¬ ∃ z : ℤ, x = z) {c e : ℚ} (hc : 0 < c) (hc' : c < 1)
    (he : x^2-(c : ℝ)*x+e = 0) : False := by
  have mon : (F (q : ℤ)).Monic := by unfold F; monicity!
  have irr (t : ℚ) (ht : x = (t : ℝ)) : False := by
    subst x
    have hr : quart (q : ℚ) t = 0 := by unfold quart at hx ⊢; exact_mod_cast hx
    have hrt : aeval t (F (q : ℤ)) = 0 := by simpa [F,quart,map_ofNat] using hr
    obtain ⟨z,hz,-⟩ := exists_integer_of_is_root_of_monic mon hrt
    change t = (z : ℚ) at hz
    exact hi ⟨z, by exact_mod_cast hz⟩
  let Q : ℚ[X] := X^2-C c*X+C e
  have mirr : Irreducible Q := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have h : Q.natDegree = 2 := by dsimp [Q]; compute_degree!
      simp [h]
    · intro t h
      have root : t^2-c*t+e = 0 := by simpa [IsRoot,Q] using h
      have rt : (t : ℝ)^2-(c : ℝ)*t+e = 0 := by exact_mod_cast root
      have eq : (x-t)*(x-(c-t)) = 0 := by linear_combination he-rt
      rcases mul_eq_zero.mp eq with h | h
      · exact irr t (sub_eq_zero.mp h)
      · exact irr (c-t) (by simpa using sub_eq_zero.mp h)
  have dvd : Q ∣ (F (q : ℤ)).map (algebraMap ℤ ℚ) := by
    by_contra h
    obtain ⟨u,v,bez⟩ := mirr.coprime_iff_not_dvd.mpr h
    have qr : aeval x Q = 0 := by simpa [Q] using he
    have fr : aeval x ((F (q : ℤ)).map (algebraMap ℤ ℚ)) = 0 := by simpa [F,quart,map_ofNat] using hx
    have := congrArg (aeval x) bez
    simp only [map_add,map_mul,qr,fr,mul_zero,add_zero,map_one] at this
    exact zero_ne_one this
  have qm : Q.Monic := by dsimp [Q]; monicity!
  obtain ⟨g,hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ mon dvd
  rw [qm.leadingCoeff,C_1,mul_one] at hg
  have eq : (g.coeff 1 : ℚ) = -c := by
    simpa [Q,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow] using congrArg (fun p : ℚ[X] => p.coeff 1) hg
  have lo : -1 < g.coeff 1 := by exact_mod_cast (show (-1 : ℚ) < g.coeff 1 by linarith)
  have hi' : g.coeff 1 < 0 := by exact_mod_cast (show (g.coeff 1 : ℚ) < 0 by linarith)
  omega

private lemma multiplicity_obstruction {q n m : ℕ} (hq : 2 ≤ q) (hn : 0 < n) {x : ℝ}
    (hx : quart (q : ℝ) x = 0) (small : x^2 < 4*q)
    (hi : ¬ ∃ z : ℤ, x = z)
    (hm : (m : ℝ)*(x-(q+1))*(4*x^3+3*x^2-6*q*x-2*q) =
      -(n : ℝ)*(q+1)*x*(x^2-2*q)) : False := by
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have x0 : x ≠ 0 := by intro h; exact hi ⟨0, by simpa using h⟩
  have w0 : x^2-2*q ≠ 0 := by
    intro h
    have eq : (q : ℝ)^2 = 0 := by
      unfold quart at hx
      linear_combination -hx+(x^2+x-q)*h
    nlinarith
  have m0 : (m : ℝ) ≠ 0 := by
    intro h
    rw [h,zero_mul,zero_mul] at hm
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr n0.ne') (by positivity)) x0) w0) hm.symm
  have rel : (((q : ℝ)+1)*n-9*m)*(x^2-4*q) = (m : ℝ)*(q-1)*(x-(10*q-8)) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x*(x^2-2*q))*_ = 0 by
      unfold quart at hx
      linear_combination (x^2-4*q)*hm-
        (m : ℝ)*(4*x^2+(4-4*q)*x-8*(q+1))*hx)).resolve_left (mul_ne_zero x0 w0)
  have xb : x-(10*q-8) < 0 := by nlinarith [sq_nonneg (x-1)]
  have den : ((q : ℝ)+1)*n-9*m ≠ 0 := by
    intro h
    rw [h,zero_mul] at rel
    exact (mul_ne_zero (mul_ne_zero m0 (by linarith)) xb.ne) rel.symm
  let c : ℚ := ((m : ℚ)*(q-1))/(((q : ℚ)+1)*n-9*m)
  have ce : (c : ℝ)*(x-(10*q-8)) = x^2-4*q := by
    have cast_c : (c : ℝ) = ((m : ℝ)*(q-1))/(((q : ℝ)+1)*n-9*m) := by
      unfold c; push_cast; rfl
    rw [cast_c,div_mul_eq_mul_div,(div_eq_iff den)]
    linear_combination -rel
  have cpos : 0 < (c : ℝ) := by
    by_contra! h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h xb.le]
  have clt : (c : ℝ) < 1 := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) xb.le,sq_nonneg (x-1/2)]
  apply quadratic_obstruction hx hi (c := c) (e := (10*(q : ℚ)-8)*c-4*q)
    (by exact_mod_cast cpos) (by exact_mod_cast clt)
  push_cast
  linear_combination -ce

private def co (q : ℝ) : ℕ → ℝ
  | 0 => q^2
  | 1 => -(2*q)
  | 2 => -(3*q)
  | 3 | 4 => 1
  | _ => 0

private lemma spectral {n a : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (sym : A.IsHermitian) (ann : aeval A ((X-C ((a : ℝ)+3))*F ((a : ℝ)+2)) = 0)
    (t1 : A.trace = 0) (t2 : (A^2).trace = n*((a : ℝ)+3)) (t3 : (A^3).trace = 0)
    (t4 : (A^4).trace = n*((a : ℝ)+3)*(2*((a : ℝ)+3)-1)) : False := by
  let q : ℕ := a+2
  let d : ℕ := a+3
  have q2 : 2 ≤ q := by dsimp [q]; omega
  obtain ⟨x,hx,small,hi⟩ := noninteger_root (q := (q : ℝ)) (by exact_mod_cast q2)
  have poly : ∑ i ∈ range (4+1), C (co q i)*X^i = F (q : ℝ) := by
    norm_num [sum_range_succ, F, co]; ring
  have ann' : aeval A ((X-C (d : ℝ))*∑ i ∈ range (4+1), C (co q i)*X^i) = 0 := by
    rw [poly]; simpa [q,d] using ann
  have root : ∑ i ∈ range (4+1), co q i*x^i = 0 := by
    norm_num [sum_range_succ,co]; unfold quart at hx; linarith
  obtain ⟨m, hm⟩ := multiplicity_relation sym (d : ℝ) (co q) 4 ann' x root
  apply multiplicity_obstruction (m := m) q2 hn hx small hi
  norm_num [sum_range_succ, co, t1, t2, t3, t4, d, q] at hm
  dsimp [q]; push_cast
  linear_combination hm

/-- The Moore bound cannot be attained at diameter four and degree at least three. -/
public theorem upper {d : ℕ} (hd : 3 ≤ d) :
    DegreeDiameter.UpperBound d 4 (d * ∑ j ∈ range 4, (d-1)^j) := by
  intro n G spec
  classical
  have moore := DegreeDiameterMoore.upper d 4 n G spec
  by_contra! h
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have card : Fintype.card (Fin n) = 1 + d * ∑ j ∈ range 4, (d-1)^j := by
    rw [Fintype.card_fin]; omega
  have deg (i : Fin n) : G.degree i ≤ d := by
    refine le_trans (le_of_eq ?_) (spec.1 i)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have conn : G.Connected := ⟨fun u v => (spec.2 u v).choose.reachable⟩
  have diam (u v : Fin n) : G.dist u v ≤ 4 := by
    obtain ⟨p,hp⟩ := spec.2 u v
    exact (dist_le p).trans hp
  have ann := aeval_moore_poly conn deg diam card (by omega) (by decide)
  have tr (t : ℕ) (ht : t ≤ 4) := trace_adj_pow conn deg diam card (by omega) ht
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, d = a+3 := ⟨d-3, by omega⟩
  have eq : ∑ i ∈ range (4+1), Gp (a+3) i = F ((a : ℝ)+2) := by
    norm_num [sum_range_succ, Gp, wt, F, map_ofNat]; ring
  rw [eq] at ann
  apply spectral (a := a) hn (G.isHermitian_adjMatrix ℝ)
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using ann) (G.trace_adjMatrix ℝ)
  · simpa [cf, wt, shift] using tr 2 (by decide)
  · simpa [cf, wt, shift] using tr 3 (by decide)
  · have h4 := tr 4 (by decide)
    simp [cf,wt,shift] at h4
    linear_combination h4

public theorem upper_six_four : DegreeDiameter.UpperBound 6 4 936 :=
  upper (d := 6) (by decide)

end LeapsInBounds.Proofs.DegreeDiameterMooreQuartic
