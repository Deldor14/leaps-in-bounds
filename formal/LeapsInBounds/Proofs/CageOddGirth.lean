module

public import LeapsInBounds.Proofs.CagePrimeGirth
import all LeapsInBounds.Proofs.CagePrimeGirth
import LeapsInBounds.Proofs.DegreeDiameterDamerellSpectral
import all LeapsInBounds.Proofs.MooreBound
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-!
# An odd-girth divisibility obstruction

Newton's identities identify the first nonzero odd power sum of a
symmetric integral adjacency matrix as an integer multiple of its
exponent. This removes primality from the middle-edge count.
-/

namespace LeapsInBounds.Proofs.CageOddGirth

open Finset Matrix Polynomial SimpleGraph DegreeDiameterDamerell CagePrimeGirth

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma odd_trace_zero {k j : ℕ} (conn : G.Connected) (girth : G.egirth = 2*k+1)
    (lt : j < k) : (G.adjMatrix ℕ ^ (2*j+1)).trace = 0 := by
  classical
  let A := G.adjMatrix ℕ
  have support {u v : Fin n} (nz : (A^j) u v ≠ 0) : G.dist u v ≤ j ∧ G.dist u v % 2 = j % 2 := by
    change (G.adjMatrix ℕ ^ j) u v ≠ 0 at nz
    rw [adjMatrix_pow_apply_eq_card_walk] at nz
    obtain ⟨⟨p,hp⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero nz)
    change p.length = j at hp
    exact ⟨hp ▸ dist_le p,by rw [←hp]; exact parity G conn girth p (by omega)⟩
  have zero {v u w : Fin n} (e : G.Adj u w) : (A^j) v u*(A^j) w v = 0 := by
    by_contra ne
    obtain ⟨hu,hw⟩ := mul_ne_zero_iff.mp ne
    obtain ⟨lu,pu⟩ := support hu
    obtain ⟨lw,pw⟩ := support hw
    rw [dist_comm (u := v) (v := u)] at lu pu
    have neq := different G conn girth e (by omega : G.dist u v < k)
    rcases nbr_dist u v w e with h | h | h <;> omega
  have diag (v : Fin n) : (A^(2*j+1)) v v = 0 := by
    rw [show 2*j+1 = j+(1+j) by omega,pow_add,pow_add,pow_one,Matrix.mul_apply]
    apply sum_eq_zero
    intro u _
    rw [adjMatrix_mul_apply,Finset.mul_sum]
    exact sum_eq_zero fun w hw => zero ((G.mem_neighborFinset u w).mp hw)
  change (A^(2*j+1)).trace = 0
  simp [Matrix.trace,Matrix.diag,diag]

private lemma newton {g : ℕ} (hg : Odd g) (gn : g ≤ n)
    (early : ∀ i < g, Odd i → (G.adjMatrix ℕ ^ i).trace = 0) :
    g ∣ (G.adjMatrix ℕ ^ g).trace := by
  classical
  let A := G.adjMatrix ℝ
  let sym : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let x := sym.eigenvalues
  let E (j : ℕ) := (univ.val.map x).esymm j
  let S (j : ℕ) := ∑ i, (x i)^j
  have tr (j : ℕ) : S j = ((G.adjMatrix ℕ ^ j).trace : ℝ) := by
    have h := trace_aeval sym ((X : ℝ[X])^j)
    have h' : (G.adjMatrix ℝ ^ j).trace = S j := by simpa [S,x,A] using h
    rw [← h']
    simp [Matrix.trace,Matrix.diag,adjMatrix_pow_apply_eq_card_walk]
  have low {i : ℕ} (hi : i < g) (odd : Odd i) : S i = 0 := by rw [tr,early i hi odd]; norm_num
  have relation {j : ℕ} (le : j ≤ g) (oj : Odd j)
      (prev : ∀ i < j, Odd i → E i = 0) : S j = j * E j := by
    have pos : 0 < j := by obtain ⟨v,hv⟩ := oj; omega
    have id := congrArg (MvPolynomial.aeval x)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) ℝ j pos)
    have pval (a : ℕ) : MvPolynomial.aeval x (MvPolynomial.psum (Fin n) ℝ a) = S a := by
      simp [MvPolynomial.psum,S]
    have eval (a : ℕ) : MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℝ a) = E a :=
      MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℝ a x
    simp only [map_sub,map_mul,map_pow,map_one,map_neg,map_natCast,map_sum,pval,eval] at id
    have vanish (a : ℕ × ℕ) (ha : a ∈ (antidiagonal j).filter (fun a => a.1 ∈ Set.Ioo 0 j)) :
        (-1 : ℝ)^a.1 * E a.1 * S a.2 = 0 := by
      obtain ⟨hh,lt⟩ := mem_filter.mp ha
      have total := mem_antidiagonal.mp hh
      obtain ⟨h0,hj⟩ := lt
      rcases Nat.even_or_odd a.1 with h | h
      · have ho : Odd a.2 := by obtain ⟨v,hv⟩ := h; obtain ⟨w,hw⟩ := oj; exact ⟨w-v,by omega⟩
        rw [low (by omega) ho,mul_zero]
      · rw [prev _ hj h,mul_zero,zero_mul]
    rw [sum_eq_zero vanish,sub_zero] at id
    have sign : (-1 : ℝ)^(j+1) = 1 := by obtain ⟨v,hv⟩ := oj; exact (show Even (j+1) from ⟨v+1,by omega⟩).neg_one_pow
    rwa [sign,one_mul] at id
  have e0 : ∀ j < g, Odd j → E j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro lt odd
      have rel := relation lt.le odd fun i hi oi => ih _ hi (hi.trans lt) oi
      rw [low lt odd] at rel
      have jpos : 0 < j := by obtain ⟨v,hv⟩ := odd; omega
      exact (mul_eq_zero.mp rel.symm).resolve_left (by positivity)
  have last := relation le_rfl hg e0
  have co := Polynomial.coeff_eq_esymm_roots_of_splits sym.splits_charpoly (k := n-g)
    (by rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]; omega)
  have roots : A.charpoly.roots = univ.val.map x := by simpa [x] using sym.roots_charpoly_eq_eigenvalues
  rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,show n-(n-g) = g by omega,
    A.charpoly_monic.leadingCoeff,one_mul,roots,hg.neg_one_pow,neg_one_mul] at co
  let z := -((G.adjMatrix ℤ).charpoly.coeff (n-g))
  have lift : (G.adjMatrix ℤ).map (Int.castRingHom ℝ) = A := by ext u v; simp [A,adjMatrix_apply]
  have ez : (z : ℝ) = E g := by
    have he := congrArg (fun h : ℝ[X] => h.coeff (n-g)) (Matrix.charpoly_map (G.adjMatrix ℤ) (Int.castRingHom ℝ))
    rw [lift,Polynomial.coeff_map,co] at he
    change -(E g) = (((G.adjMatrix ℤ).charpoly.coeff (n-g) : ℤ) : ℝ) at he
    dsimp [z]; push_cast; linarith
  rw [tr,←ez] at last
  have di : (g : ℤ) ∣ ((G.adjMatrix ℕ ^ g).trace : ℤ) := ⟨z,by exact_mod_cast last⟩
  exact_mod_cast di

omit [DecidableRel G.Adj] in
private lemma girth_le {g : ℕ} (h : G.egirth = g) : g ≤ n := by
  have cyc : ¬ G.IsAcyclic := by rw [← egirth_eq_top,h]; simp
  obtain ⟨v,p,hp,eq⟩ := G.exists_egirth_eq_length.mpr cyc
  have len : g = p.length := by exact_mod_cast h.symm.trans eq
  simpa [len,Nat.card_eq_fintype_card] using hp.length_le_natCard

/-- At every odd girth, including composite girth, the Moore-order and
excess-one candidates satisfy a divisibility test from the length-girth trace. -/
public theorem girth_dvd {n d k : ℕ} [Nonempty (Fin n)] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (reg : ∀ i, G.degree i = d) (hd : 0 < d) (hk : 1 ≤ k)
    (girth : G.egirth = 2*k+1) (small : n ≤ moore d k+1) (overlap : n < 2*moore d k) :
    2*k+1 ∣ n*(d*(d-1)^k - (n-moore d k)*d) := by
  have conn := CagePrimeGirth.connected G hk reg girth overlap
  have diag (v : Fin n) : (G.adjMatrix ℕ ^ (2*k+1)) v v = d*(d-1)^k - (n-moore d k)*d :=
    Nat.eq_sub_of_add_eq (CagePrimeGirth.diagonal G conn reg hd hk girth small v)
  have tr : (G.adjMatrix ℕ ^ (2*k+1)).trace = n*(d*(d-1)^k - (n-moore d k)*d) := by
    simp [Matrix.trace,Matrix.diag,diag]
  rw [←tr]
  apply newton G ⟨k,rfl⟩ (girth_le G (g := 2*k+1) (by exact_mod_cast girth))
  rintro i hi ⟨j,hj⟩
  rw [hj]
  exact odd_trace_zero G conn girth (by omega)

/-- The Moore order 3201 and the excess-one order 3202 both fail modulo nine. -/
public theorem lower_eight_nine : Cage.LowerBound 8 9 3203 := by
  intro n hn G spec
  classical
  have base : 3201 ≤ n := by
    by_contra! h
    exact MooreBound.odd 8 4 n h G spec
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have reg (v : Fin n) : G.degree v = 8 := by
    rw [← spec.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have m : moore 8 4 = 3201 := by decide
  have div := girth_dvd (k := 4) G reg (by decide) (by decide) spec.2 (by omega) (by omega)
  rw [m] at div
  interval_cases n <;> norm_num at div

end LeapsInBounds.Proofs.CageOddGirth
