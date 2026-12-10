module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-!
# Eigenvalues of a two-regular graph

Along a directed edge `u,v` consider the label `f(v) − z⁻¹ f(u)`,
where `z + z⁻¹` is the eigenvalue of `f`. At the next edge of a
nonbacktracking walk this label is multiplied by `z`. A nonzero label
and the finite number of directed edges bound the order of `z`.
-/

namespace LeapsInBounds.Proofs.CageOutlierCycles

open SimpleGraph Finset Matrix Polynomial

/-- Each adjacency eigenvalue other than the two endpoints has the
form `z+z⁻¹` with `z` a primitive root of order at most the number
of directed edges. -/
public theorem eigenvalue {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (reg : ∀ i,H.degree i=2) {μ : ℂ} (pos : μ≠2) (neg : μ≠-2)
    (f : Fin n → ℂ) (ne : f≠0) (eigen : H.adjMatrix ℂ *ᵥ f=μ • f) :
    ∃ (m : ℕ) (z : ℂ), 2<m ∧ m≤2*n ∧ IsPrimitiveRoot z m ∧ μ=z+z⁻¹ := by
  classical
  let P : ℂ[X] := X^2-C μ*X+1
  have deg : P.natDegree=2 := by dsimp [P]; compute_degree!
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega : 0<P.natDegree)))
  have quad : z^2-μ*z+1=0 := by simpa [Polynomial.IsRoot,P] using hz
  have nz : z≠0 := by intro h; simp [h] at quad
  have mu : μ=z+z⁻¹ := by field_simp [nz]; linear_combination -quad
  have zsq : z^2≠1 := by
    intro he
    rcases sq_eq_one_iff.mp he with h | h
    · apply pos; rw [mu,h]; norm_num
    · apply neg; rw [mu,h]; norm_num
  let D := Σ i : Fin n, ↑(H.neighborFinset i)
  let weight (a : D) : ℂ := f a.2.val - z⁻¹*f a.1
  have cardinal : Fintype.card D=2*n := by
    change Fintype.card (Σ i : Fin n, ↑(H.neighborFinset i))=2*n
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe,card_neighborFinset_eq_degree,reg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  have seed : ∃ a : D, weight a≠0 := by
    by_contra! zero
    apply ne; funext i; change f i=0
    have size : #(H.neighborFinset i)=2 := (H.card_neighborFinset_eq_degree i).trans (reg i)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < #(H.neighborFinset i))
    have edge := (H.mem_neighborFinset i j).mp hj
    have e1 := zero ⟨i,⟨j,hj⟩⟩
    have e2 := zero ⟨j,⟨i,(H.mem_neighborFinset j i).mpr edge.symm⟩⟩
    change f j-z⁻¹*f i=0 at e1
    change f i-z⁻¹*f j=0 at e2
    field_simp [nz] at e1 e2
    apply (mul_eq_zero.mp (show (z^2-1)*f i=0 by linear_combination z*e2+e1)).resolve_left (sub_ne_zero.mpr zsq)
  have next (a : D) : ∃ b : D, weight b=z*weight a := by
    obtain ⟨i,⟨j,hj⟩⟩ := a
    have edge := (H.mem_neighborFinset i j).mp hj
    have ji := (H.mem_neighborFinset j i).mpr edge.symm
    have size : #((H.neighborFinset j).erase i)=1 := by rw [card_erase_of_mem ji,H.card_neighborFinset_eq_degree,reg]
    obtain ⟨k,hk⟩ := card_eq_one.mp size
    have part : H.neighborFinset j = {i,k} := by rw [←insert_erase ji,hk]
    have ki : k≠i := by intro e; subst k; have := notMem_erase i (H.neighborFinset j); simp [hk] at this
    have eq := congrFun eigen j
    rw [adjMatrix_mulVec_apply] at eq
    simp [part,Ne.symm ki,Pi.smul_apply,smul_eq_mul] at eq
    refine ⟨⟨j,⟨k,by rw [part]; simp⟩⟩,?_⟩
    change f k-z⁻¹*f j=z*(f j-z⁻¹*f i)
    rw [mu] at eq
    field_simp [nz] at eq ⊢
    linear_combination eq
  choose step mult using next
  obtain ⟨a,ha⟩ := seed
  let path : ℕ → D := fun j => step^[j] a
  have wt (j : ℕ) : weight (path j)=z^j*weight a := by
    induction j with
    | zero => simp [path]
    | succ j ih =>
      change weight (step^[j+1] a)=_
      rw [Function.iterate_succ_apply',mult]
      change z*weight (path j)=_
      rw [ih,pow_succ]; ring
  obtain ⟨i,j,neij,eqij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (2*n+1) => path j.val) (by rw [cardinal,Fintype.card_fin]; omega)
  wlog lt : i.val<j.val generalizing i j
  · exact this j i neij.symm eqij.symm (by have := Fin.val_ne_of_ne neij; omega)
  have powers : z^j.val=z^i.val := mul_right_cancel₀ ha ((wt j).symm.trans ((congrArg weight eqij.symm).trans (wt i)))
  have exp : z^(j.val-i.val)=1 := by
    apply mul_right_cancel₀ (pow_ne_zero i.val nz)
    rw [←pow_add,Nat.sub_add_cancel lt.le,one_mul,powers]
  have dvd := orderOf_dvd_of_pow_eq_one exp
  have small := Nat.le_of_dvd (by omega : 0<j.val-i.val) dvd
  have op := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨j.val-i.val,by omega,exp⟩)
  have big : 2<orderOf z := by
    by_contra! h
    have h2 : orderOf z∣2 := by interval_cases orderOf z <;> decide
    exact zsq (orderOf_dvd_iff_pow_eq_one.mp h2)
  exact ⟨orderOf z,z,big,by omega,IsPrimitiveRoot.orderOf z,mu⟩

end LeapsInBounds.Proofs.CageOutlierCycles
