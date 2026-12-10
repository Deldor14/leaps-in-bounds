module

public import LeapsInBounds.Proofs.CageExcessTwoWalks
public import LeapsInBounds.Proofs.CageRegularOctagon
import all LeapsInBounds.Proofs.CageExcessTwoWalks
import all LeapsInBounds.Proofs.CageEvenTwo
import all LeapsInBounds.Proofs.CageEvenExcess
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Antipodal Frobenius traces at excess two

At length `k+1` the walks from a vertex first distinguish the neighbors
of its antipode. Symmetry of the walk matrix then implies that the
antipodal involution commutes with adjacency. Its twisted traces satisfy
Frobenius at every odd prime.
-/

namespace LeapsInBounds.Proofs.CageAntipodalTrace

open Finset Matrix SimpleGraph CageExcessTwoWalks

private lemma first_wave (q k t : ℕ) (ht : t ≤ k) :
    (∀ j, (walks ℤ q k t j).2 = 0) ∧
    ∀ j, t ≤ j → (walks ℤ q k t j).1 = if j=t then 1 else 0 := by
  induction t with
  | zero => simp [walks]
  | succ t ih =>
    obtain ⟨g,f⟩ := ih (by omega)
    have zero (j : ℕ) (hj : t < j) : (walks ℤ q k t j).1 = 0 := by
      simp [f j (by omega),show j ≠ t by omega]
    constructor
    · intro j
      simp [walks,step,radialStep,g,zero k (by omega),zero (k+2) (by omega)]
    · intro j hj
      have jp : j≠0 := by omega
      simp only [walks,step,radialStep,jp,ite_false,g,sub_self,ite_self,add_zero]
      by_cases last : j=k+2
      · subst j; simp [zero (k+1) (by omega),show k+2 ≠ t+1 by omega]
      by_cases pen : j=k+1
      · subst j; simp [zero k (by omega),show k ≠ t by omega]
      simp only [last,pen,ite_false,zero (j+1) (by omega),f (j-1) (by omega)]
      by_cases eq : j=t+1 <;> simp [eq,show j-1=t ↔ j=t+1 by omega]

private lemma first_correction (q k j : ℕ) :
    (walks ℤ q k (k+1) j).2 = if j=1 then -1 else 0 := by
  obtain ⟨g,f⟩ := first_wave q k k le_rfl
  simp [walks,step,radialStep,g,f (k+2) (by omega),f k le_rfl]

/-- At sufficiently small excess there is a unique opposite vertex.
Its permutation preserves adjacency, and hence commutes with all walk
matrices. -/
private lemma antipodes {q k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hq : 3 ≤ q) (hk : 2 ≤ k) (reg : ∀ i, G.degree i = q+1)
    (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞)) (ord : n=2*(1+q*∑ j ∈ range k,q^j)+2) :
    ∃ s : Fin n → Fin n, Function.Involutive s ∧
      (∀ i j, G.dist i j=k+2 ↔ i=s j) ∧ ∀ i j, G.Adj (s i) j ↔ G.Adj i (s j) := by
  classical
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have large : 2 ≤ ∑ j ∈ range k, q^j := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun j => q^j) (range_mono hk) (fun _ _ _ => Nat.zero_le _)
    simp [sum_range_succ] at h; omega
  have conn := CageEvenExcess.connected G (d := q) (k := k) hk reg girth (by
    rw [ord,add_mul,one_mul]; omega)
  choose s dist rad _ using CageEvenTwo.layers_general G hq hk conn reg girth ord
  have unique (i j : Fin n) : G.dist i j=k+2 ↔ i=s j := by
    refine ⟨fun h => ?_,fun h => h ▸ dist j⟩
    by_contra ne; have := rad j i ne; omega
  have inv (i : Fin n) : s (s i)=i := by
    apply Eq.symm; apply (unique i (s i)).mp; rw [dist_comm,dist]
  refine ⟨s,inv,unique,?_⟩
  have count (u v : Fin n) :
      (G.adjMatrix ℤ ^ (k+1)) u v = (walks ℤ q k (k+1) (G.dist u v)).1 +
        (if G.Adj u (s v) then -1 else 0) := by
    obtain ⟨a,far,h⟩ := walk_count (R := ℤ) G hq hk reg girth ord v
    rw [(unique a v).mp far] at h
    simpa [first_correction,dist_eq_one_iff_adj] using h (k+1) u
  intro i j
  have eq := ((G.isSymm_adjMatrix (α := ℤ)).pow (k+1)).apply i j
  rw [count,count,dist_comm (u := j) (v := i)] at eq
  rw [G.adj_comm (u := s i) (v := j)]
  by_cases a : G.Adj j (s i) <;> by_cases b : G.Adj i (s j) <;> simp [a,b] at eq ⊢

/-- Number of walks to the antipode, evaluated by the same finite table
as the ordinary return moment. -/
public def oppositeMoment (R : Type*) [Ring R] (q k t : ℕ) : R :=
  (walks R q k t (k+2)).1 + (walks R q k t 0).2

private def tabOpposite (R : Type*) [Ring R] (q k t : ℕ) : R :=
  let row := table R q k t
  (row[k+2]?.getD (0,0)).1 + (row[0]?.getD (0,0)).2

private lemma opposite_eq {R : Type*} [Ring R] (q k t : ℕ) :
    oppositeMoment R q k t = tabOpposite R q k t := by
  simp [oppositeMoment,tabOpposite,table_correct]

/-- Twisted trace congruence for a graph of excess two at even girth.
The odd prime leaves the antipodal permutation unchanged. -/
public theorem trace_test {q k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hq : 3 ≤ q) (hk : 2 ≤ k) (reg : ∀ i, G.degree i = q+1)
    (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞)) (ord : n=2*(1+q*∑ j ∈ range k,q^j)+2)
    (p t : ℕ) [Fact (Nat.Prime p)] (odd : Odd p) :
    (n : ZMod p)*oppositeMoment (ZMod p) q k (t*p) =
      (n : ZMod p)*oppositeMoment (ZMod p) q k t := by
  classical
  obtain ⟨s,inv,unique,adj⟩ := antipodes G hq hk reg girth ord
  have twice (i : Fin n) : s (s i) = i := inv i
  let A := G.adjMatrix (ZMod p)
  let P : Matrix (Fin n) (Fin n) (ZMod p) := .of fun i j => if j=s i then 1 else 0
  have left (T : Matrix (Fin n) (Fin n) (ZMod p)) (i j : Fin n) : (P*T) i j=T (s i) j := by
    simp [P,Matrix.mul_apply]
  have right (T : Matrix (Fin n) (Fin n) (ZMod p)) (i j : Fin n) : (T*P) i j=T i (s j) := by
    have eq (w : Fin n) : j = s w ↔ w = s j := by constructor <;> rintro rfl <;> simp [twice]
    simp [P,Matrix.mul_apply,eq]
  have pp : P^2=1 := by
    ext i j; rw [pow_two,left]; simp [P,twice,Matrix.one_apply,eq_comm]
  have comm : Commute P A := by
    ext i j; rw [left,right]; simp [A,adjMatrix_apply,adj]
  have trace (u : ℕ) : (P*A^u).trace=n*oppositeMoment (ZMod p) q k u := by
    have diag (i : Fin n) : (P*A^u) i i=oppositeMoment (ZMod p) q k u := by
      obtain ⟨a,far,count⟩ := walk_count (R := ZMod p) G hq hk reg girth ord i
      obtain rfl : a = s i := (unique a i).mp far
      rw [left]
      simpa [oppositeMoment,A,far] using count u (s i)
    simp [Matrix.trace,Matrix.diag,diag,nsmul_eq_mul]
  have ppower : P^p=P := by
    obtain ⟨h,hh⟩ := odd
    calc P^p = P^(2*h+1) := congrArg (fun e : ℕ => P^e) hh
         _ = P := by rw [pow_add,pow_mul,pp]; simp
  have eq := ZMod.trace_pow_card (p := p) (P*A^t)
  rwa [(comm.pow_right t).mul_pow,ppower,←pow_mul,trace,trace,ZMod.pow_card] at eq

/-- The order 6562 fails the length-15 antipodal trace test modulo five. -/
public theorem lower_four_sixteen : Cage.LowerBound 4 16 6563 := by
  intro n hn G spec
  classical
  by_cases lo : n < 6560
  · exact MooreBound.lower_4_16 n lo G spec
  by_cases z : n=6560
  · exact CageRegularOctagon.no_moore (d := 4) (by decide) (z.trans (by decide)) G spec
  by_cases one : n=6561
  · exact CageEvenExcess.no_excess_one (d := 4) (r := 8) (by decide) (by decide) (one.trans (by decide)) G spec
  have val : n=6562 := by omega
  have reg (i : Fin n) : G.degree i=4 := by
    rw [←spec.1 i,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have check := trace_test G (q := 3) (k := 7) (by decide) (by decide) reg spec.2
    (val.trans (by decide)) 5 3 (by decide)
  rw [val,opposite_eq,opposite_eq] at check
  exact (by decide +kernel : ¬ _) check

end LeapsInBounds.Proofs.CageAntipodalTrace
