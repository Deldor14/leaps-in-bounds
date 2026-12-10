module

public import LeapsInBounds.Proofs.CageMooreDiameter
public import LeapsInBounds.Proofs.DegreeDiameterSmallDefect
import all LeapsInBounds.Proofs.CageRobertson
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Prime traces in girth-five graphs at small excess

For an order of the form d²+1+e, where e is zero or one, the matrix Q
of missing pairs satisfies Q²=eI. Keeping both traces tr(A^j) and
tr(A^j Q) makes the next pair computable from the preceding two.
At a prime exponent the first component must be divisible by the prime.
-/

namespace LeapsInBounds.Proofs.CageSmallExcessTrace

open SimpleGraph Matrix Finset
open CageRobertson (A J Q Mat rows identity symmetric matching ones)

/-- Adjacency trace and mixed adjacency/excess trace at exponent k. -/
public def traces (d n e : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n, 0)
  | 1 => (0, 0)
  | k+2 =>
    let x := traces d n e k
    let y := traces d n e (k+1)
    ((d-1)*x.1 + d^k*n - (y.1+x.2),
     (d-1)*x.2 + d^k*(e*n) - (y.2+e*x.1))

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private theorem trace_exact {a e : ℕ} (hd : ∀ i, G.degree i = a+1)
    (hg : G.egirth = 5) (ord : n = (a+1)^2+1+e) (he : e ≤ 1) (k : ℕ) :
    (traces (a+1) n e k).1 = (A G ^ k).trace := by
  have row (i : Fin n) : ∑ j, Q G a i j = e := by
    rw [rows G hd hg, ord]; omega
  have hi := identity G hd hg
  have hQQ := matching (Q G a) (symmetric G a) he row
  have hJQ : J * Q G a = e • J := by
    ext i j
    simp only [J, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.smul_apply, nsmul_eq_mul, mul_one]
    calc ∑ k, Q G a k j = ∑ k, Q G a j k := sum_congr rfl fun k _ => symmetric G a k j
         _ = e := row j
  have tq : (Q G a).trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have square : (A G ^ 2) i i = a + 1 := by rw [pow_two, G.adjMatrix_mul_self_apply_self, hd]; rfl
    simp [Matrix.diag, Q, square, A]
  have taq : (A G * Q G a).trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change (A G * Q G a) i i = 0
    rw [G.adjMatrix_mul_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have adj := ((G.mem_neighborFinset i j).mp hj).symm
    simp [Q, Matrix.one_apply, adj.ne, A, adjMatrix_apply, adj]
  let t (k : ℕ) := (A G ^ k).trace
  let s (k : ℕ) := (A G ^ k * Q G a).trace
  have base (k : ℕ) :
      A G ^ (k+2) + A G ^ (k+1) + A G ^ k * Q G a = a • A G ^ k + ((a + 1)^k : ℕ) • J := by
    calc _ = A G ^ k * (A G ^ 2 + A G + Q G a) := by
              rw [mul_add, mul_add, ← pow_add, ← pow_succ]
         _ = _ := by rw [hi, mul_add, Matrix.mul_smul, mul_one, ones G hd]
  have trJ : (J : Mat n).trace = n := by simp [J, Matrix.trace, Matrix.diag]
  have pure (k : ℕ) : t (k+2) + t (k+1) + s k = a*t k + (a + 1)^k*n := by
    have h := congrArg Matrix.trace (base k)
    simp only [Matrix.trace_add, Matrix.trace_smul, trJ] at h
    simpa [t, s] using h
  have mixed (k : ℕ) : s (k+2) + s (k+1) + e*t k = a*s k + (a + 1)^k*(e*n) := by
    have h := congrArg (fun M : Mat n => (M * Q G a).trace) (base k)
    simp only [add_mul, Matrix.smul_mul, hJQ, Matrix.mul_assoc (A G ^ k) (Q G a) (Q G a),
      ← pow_two (Q G a), hQQ, Matrix.mul_smul, mul_one, Matrix.trace_add, Matrix.trace_smul, trJ] at h
    simpa [t, s] using h
  have eqpair (j : ℕ) : traces (a+1) n e j = (t j, s j) := by
    induction j using Nat.twoStepInduction with
    | zero => simp [traces, t, s, tq]
    | one => simp [traces, t, s, A, taq]
    | more j h0 h1 =>
      have u := pure j
      have v := mixed j
      simp only [traces, h0, h1, Nat.add_sub_cancel]
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  exact congrArg Prod.fst (eqpair k)

/-- Any prime can test a proposed excess-zero or excess-one order. -/
public theorem prime_dvd_trace {a e p : ℕ} (hd : ∀ i, G.degree i = a+1)
    (hg : G.egirth = 5) (ord : n = (a+1)^2+1+e) (he : e ≤ 1)
    (hp : Nat.Prime p) : p ∣ (traces (a+1) n e p).1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let f := Nat.castRingHom (ZMod p)
  have tr0 : (f.mapMatrix (A G)).trace = 0 := by
    change ((A G).map f).trace = 0
    rw [← AddMonoidHom.map_trace, G.trace_adjMatrix ℕ, map_zero]
  have mapped : (f.mapMatrix (A G)^p).trace = f ((A G^p).trace) := by
    rw [← map_pow]
    exact (AddMonoidHom.map_trace f (A G^p)).symm
  have congr := ZMod.trace_pow_card (p := p) (f.mapMatrix (A G))
  rw [mapped, tr0, zero_pow hp.ne_zero] at congr
  rw [trace_exact G hd hg ord he]
  exact (ZMod.natCast_eq_zero_iff _ _).mp congr

/-- Exclude the Moore order by diameter and the next order by a prime trace. -/
public theorem lower_of_prime {a u p : ℕ} (upper : DegreeDiameter.UpperBound (a+1) 2 u)
    (strict : u < (a+1)^2+1) (hp : Nat.Prime p)
    (residue : ¬ p ∣ (traces (a+1) ((a+1)^2+2) 1 p).1) :
    Cage.LowerBound (a+1) 5 ((a+1)^2+3) := by
  have moore : (a+1)^2+1 = 1 + (a+1) * ∑ j ∈ range 2, ((a+1)-1)^j := by
    simp [Finset.sum_range_succ, pow_two]
    ring
  have bound := CageMooreDiameter.lower_of_diameter moore upper strict
  intro m hm H hH
  classical
  by_cases small : m < (a+1)^2+1+1
  · exact bound m small H hH
  have order : m = (a+1)^2+2 := by omega
  have hd (i : Fin m) : H.degree i = a+1 := by
    rw [← hH.1 i, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have h := prime_dvd_trace H hd hH.2 (e := 1) (by omega) (by decide) hp
  exact residue (order ▸ h)

public theorem lower_12_5 : Cage.LowerBound 12 5 147 :=
  lower_of_prime (a := 11) (p := 7) DegreeDiameterSmallDefect.upper_12_two
    (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.CageSmallExcessTrace
