module

public import LeapsInBounds.Proofs.MooreBound
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Counting pentagons in regular graphs of girth five

In Robertson's proof for degree four, the radius-two ball misses at most
one vertex at orders 17 and 18 (Bull. Amer. Math. Soc. 70, p. 824).
The same fifth-trace calculation works in arbitrary regular degree. Its
reduction modulo five excludes both orders at every degree congruent
to four modulo five. It recovers the historical bound 199 in degree 14.
-/

namespace LeapsInBounds.Proofs.CageRobertson

open SimpleGraph Matrix Finset

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ
private def J {n : ℕ} : Mat n := .of fun _ _ => 1

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
private abbrev A := G.adjMatrix ℕ

/-- Count a missing short path, with the backtracks on the diagonal removed. -/
private def Q (a : ℕ) : Mat n := .of fun i j =>
  a * (1 : Mat n) i j + 1 - ((A G ^ 2) i j + A G i j)

omit [DecidableRel G.Adj] in
private lemma two_path {i j k : Fin n} (hi : G.Adj i k) (hj : G.Adj k j) (hne : i ≠ j) :
    (Walk.cons hi hj.toWalk).IsPath := by
  simp [Adj.toWalk, hi.ne, hj.ne, hne]

private lemma offdiag (hg : G.egirth = 5) {i j : Fin n} (hne : i ≠ j) :
    (A G ^ 2) i j + A G i j ≤ 1 := by
  classical
  let S := (G.neighborFinset i).filter fun k => G.Adj k j
  have membership {k : Fin n} (h : k ∈ S) : G.Adj i k ∧ G.Adj k j := by simpa [S] using h
  have walks : (A G ^ 2) i j = S.card := by
    rw [pow_two, G.adjMatrix_mul_apply]
    simp [S, A, adjMatrix_apply]
  have girth : (4 : ℕ∞) < G.egirth := by rw [hg]; decide
  rw [walks]
  by_cases edge : G.Adj i j
  · have empty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro k hk
      obtain ⟨hi,hj⟩ := membership hk
      have eq := MooreBound.eq_of_isPath girth (two_path G hi hj hne) edge.isPath_toWalk
        (by simp [Adj.toWalk])
      have := congrArg Walk.length eq
      simp [Adj.toWalk] at this
    simp [empty, A, adjMatrix_apply, edge]
  · have small : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro k hk l hl
      obtain ⟨hi,hj⟩ := membership hk
      obtain ⟨hi',hj'⟩ := membership hl
      have eq := MooreBound.eq_of_isPath girth (two_path G hi hj hne) (two_path G hi' hj' hne)
        (by simp [Adj.toWalk])
      exact congrArg (fun w => w.getVert 1) eq
    simpa [A, adjMatrix_apply, edge] using small

private lemma identity {a : ℕ} (hd : ∀ i, G.degree i = a + 1) (hg : G.egirth = 5) :
    A G ^ 2 + A G + Q G a = a • (1 : Mat n) + J := by
  ext i j
  change (A G ^ 2) i j + A G i j +
    (a * (1 : Mat n) i j + 1 - ((A G ^ 2) i j + A G i j)) = a * (1 : Mat n) i j + 1
  apply Nat.add_sub_of_le
  by_cases h : i = j
  · subst j; simp [A, pow_two, G.adjMatrix_mul_self_apply_self, hd]
  · simpa [Matrix.one_apply, h] using offdiag G hg h

private lemma ones {a : ℕ} (hd : ∀ i, G.degree i = a + 1) (k : ℕ) :
    A G ^ k * J = ((a + 1) ^ k : ℕ) • J := by
  have step : A G * J = (a + 1) • J := by ext i j; simp [A, J, hd]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, step, smul_smul, pow_succ]

private lemma symmetric (a : ℕ) (i j : Fin n) : Q G a i j = Q G a j i := by
  have ha := G.isSymm_adjMatrix (α := ℕ)
  simp only [Q, Matrix.of_apply, A]
  rw [ha.apply i j, (ha.pow 2).apply i j]
  by_cases h : i = j
  · subst j; rfl
  · simp [h, Ne.symm h]

private lemma rows {a : ℕ} (hd : ∀ i, G.degree i = a + 1) (hg : G.egirth = 5) (i : Fin n) :
    ∑ j, Q G a i j = n - ((a + 1)^2 + 1) := by
  have row (k : ℕ) : ∑ j, (A G ^ k) i j = (a + 1) ^ k := by
    have := congrFun (congrFun (ones G hd k) i) i
    simpa [Matrix.mul_apply, J] using this
  have r1 : ∑ j, A G i j = a + 1 := by simpa using row 1
  have h := congrArg (fun M : Mat n => ∑ j, M i j) (identity G hd hg)
  simp only [Matrix.add_apply, Finset.sum_add_distrib] at h
  rw [row 2, r1] at h
  simp [J, Matrix.one_apply] at h
  omega

/-- The missing pairs form a matching when their row sum is at most one. -/
private lemma matching (M : Mat n) (sym : ∀ i j, M i j = M j i)
    {e : ℕ} (he : e ≤ 1) (row : ∀ i, ∑ j, M i j = e) :
    M ^ 2 = e • (1 : Mat n) := by
  ext i j
  rw [pow_two, Matrix.mul_apply]
  by_cases same : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, nsmul_eq_mul, mul_one]
    rw [← row i]
    apply sum_congr rfl
    intro k _
    rw [sym k i]
    have bound := single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_univ k)
    rw [row] at bound
    rcases (by omega : M i k = 0 ∨ M i k = 1) with z | z <;> simp [z]
  · simp only [Matrix.smul_apply, Matrix.one_apply, ite_eq_right same, smul_zero]
    apply sum_eq_zero
    intro k _
    rw [sym i k]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := M k) (s := {i,j}) (t := univ)
      (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    simp [same, row] at h
    rcases (by omega : M k i = 0 ∨ M k j = 0) with z | z <;> simp [z]

/-- The order, degree, and number of vertices outside a radius-two ball
satisfy this congruence whenever that number is zero or one. -/
public theorem pentagon_congruence {a e : ℕ} (hd : ∀ i, G.degree i = a + 1)
    (hg : G.egirth = 5) (ord : n = (a + 1)^2 + 1 + e) (he : e ≤ 1) :
    (n : ZMod 5) * (a + 1) * a^2 = n * (a + 1) * e := by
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
  have t0 : t 0 = n := by simp [t]
  have t1 : t 1 = 0 := by simp [t,A]
  have s0 : s 0 = 0 := by simpa [s] using tq
  have s1 : s 1 = 0 := by simpa [s] using taq
  have p0 := pure 0
  have p1 := pure 1
  have p2 := pure 2
  have p3 := pure 3
  have m0 := mixed 0
  have m1 := mixed 1
  have count : t 5 + n * (a+1) * e = n * (a+1) * a^2 := by
    simp only [t0, t1, s0, s1, zero_add, add_zero, mul_zero, pow_zero,
      one_mul, pow_one] at p0 p1 p2 p3 m0 m1
    zify at p0 p1 p2 p3 m0 m1 ⊢
    linear_combination p3 - p2 - m1 + (a+1) * p1 - (2*a+1) * p0 + 2 * m0
  let f := Nat.castRingHom (ZMod 5)
  have mapped : (f.mapMatrix (A G) ^ 5).trace = f (t 5) := by
    rw [← map_pow]; exact (AddMonoidHom.map_trace f (A G ^ 5)).symm
  have tr0 : (f.mapMatrix (A G)).trace = 0 := by
    change ((A G).map f).trace = 0
    rw [← AddMonoidHom.map_trace, G.trace_adjMatrix ℕ, map_zero]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have frob := ZMod.trace_pow_card (p := 5) (f.mapMatrix (A G))
  rw [mapped, tr0, zero_pow (by decide : 5 ≠ 0)] at frob
  have hcount := congrArg f count
  rw [map_add, frob, zero_add] at hcount
  simpa [f] using hcount.symm

/-- The pentagon congruence excludes both the Moore order and one vertex
above it in every degree congruent to four modulo five. -/
public theorem lower_of_mod_five (d : ℕ) (modulus : d % 5 = 4) :
    Cage.LowerBound d 5 (d^2 + 3) := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, by omega⟩
  intro n hn G hG
  classical
  have lower : (a + 1)^2 + 1 ≤ n := by
    by_contra! h
    apply MooreBound.odd (a + 1) 2 n _ G hG
    simpa [Finset.sum_range_succ, pow_two, Nat.mul_comm, Nat.add_comm] using h
  have hd (i : Fin n) : G.degree i = a + 1 := by
    rw [← hG.1 i, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  let e := n - ((a+1)^2 + 1)
  have he : e ≤ 1 := by dsimp [e]; omega
  have ord : n = (a+1)^2 + 1 + e := by dsimp [e]; omega
  have cong := pentagon_congruence G hd hG.2 ord he
  have ha : (a : ZMod 5) = 3 := by
    change (a : ZMod 5) = ((3 : ℕ) : ZMod 5)
    apply (ZMod.natCast_eq_natCast_iff' a 3 5).mpr
    omega
  have ez : e = 0 ∨ e = 1 := by omega
  rcases ez with h | h <;> rw [ord, h] at cong <;> push_cast at cong <;> rw [ha] at cong
  · exact (by decide : ¬ ((((3 : ZMod 5)+1)^2+1+0)*(3+1)*3^2 =
        ((3+1)^2+1+0)*(3+1)*0)) cong
  · exact (by decide : ¬ ((((3 : ZMod 5)+1)^2+1+1)*(3+1)*3^2 =
        ((3+1)^2+1+1)*(3+1)*1)) cong

/-- Robertson's lower bound, attained by the 19-vertex Robertson graph. -/
public theorem lower : Cage.LowerBound 4 5 19 := lower_of_mod_five 4 (by decide)

/-- The historical lower bound of 199 in degree fourteen. -/
public theorem lower_14_5 : Cage.LowerBound 14 5 199 := lower_of_mod_five 14 (by decide)

end LeapsInBounds.Proofs.CageRobertson
