module

public import LeapsInBounds.Proofs.MooreBound
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# The Robertson cage has at least 19 vertices

In a 4-regular graph of girth five and order 17 or 18, the radius-two
ball at each vertex misses at most one vertex. Robertson counts
pentagons to exclude both orders (Bull. Amer. Math. Soc. 70, p. 824).
Here the fifth adjacency trace counts their oriented, rooted walks.
-/

namespace LeapsInBounds.Proofs.CageRobertson

open SimpleGraph Matrix Finset

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ
private def J {n : ℕ} : Mat n := .of fun _ _ => 1

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
private abbrev A := G.adjMatrix ℕ

/-- Count a missing short path, with the backtracks on the diagonal removed. -/
private def Q : Mat n := .of fun i j =>
  3 * (1 : Mat n) i j + 1 - ((A G ^ 2) i j + A G i j)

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

private lemma identity (hd : ∀ i, G.degree i = 4) (hg : G.egirth = 5) :
    A G ^ 2 + A G + Q G = 3 • (1 : Mat n) + J := by
  ext i j
  change (A G ^ 2) i j + A G i j +
    (3 * (1 : Mat n) i j + 1 - ((A G ^ 2) i j + A G i j)) = 3 * (1 : Mat n) i j + 1
  apply Nat.add_sub_of_le
  by_cases h : i = j
  · subst j; simp [A, pow_two, G.adjMatrix_mul_self_apply_self, hd]
  · simpa [Matrix.one_apply, h] using offdiag G hg h

private lemma ones (hd : ∀ i, G.degree i = 4) (k : ℕ) :
    A G ^ k * J = (4 ^ k : ℕ) • J := by
  have step : A G * J = 4 • J := by ext i j; simp [A, J, hd]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, step, smul_smul, pow_succ]

private lemma symmetric (i j : Fin n) : Q G i j = Q G j i := by
  have ha := G.isSymm_adjMatrix (α := ℕ)
  simp only [Q, Matrix.of_apply, A]
  rw [ha.apply i j, (ha.pow 2).apply i j]
  by_cases h : i = j
  · subst j; rfl
  · simp [h, Ne.symm h]

private lemma rows (hd : ∀ i, G.degree i = 4) (hg : G.egirth = 5) (i : Fin n) :
    ∑ j, Q G i j = n - 17 := by
  have row (k : ℕ) : ∑ j, (A G ^ k) i j = 4 ^ k := by
    have := congrFun (congrFun (ones G hd k) i) i
    simpa [Matrix.mul_apply, J] using this
  have r1 : ∑ j, A G i j = 4 := by simpa using row 1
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

private lemma residues : (612 : ZMod 5) ≠ 0 ∧ (576 : ZMod 5) ≠ 0 := by decide

private lemma impossible (hd : ∀ i, G.degree i = 4) (hg : G.egirth = 5)
    (ord : n = 17 ∨ n = 18) : False := by
  let e := n - 17
  have he : e ≤ 1 := by dsimp [e]; omega
  have hi := identity G hd hg
  have hQQ := matching (Q G) (symmetric G) he (rows G hd hg)
  have hJQ : J * Q G = e • J := by
    ext i j
    simp only [J, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.smul_apply, nsmul_eq_mul, mul_one]
    calc ∑ k, Q G k j = ∑ k, Q G j k := sum_congr rfl fun k _ => symmetric G k j
         _ = e := rows G hd hg j
  have tq : (Q G).trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have square : (A G ^ 2) i i = 4 := by rw [pow_two, G.adjMatrix_mul_self_apply_self, hd]; rfl
    simp [Matrix.diag, Q, square, A]
  have taq : (A G * Q G).trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change (A G * Q G) i i = 0
    rw [G.adjMatrix_mul_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have adj := ((G.mem_neighborFinset i j).mp hj).symm
    simp [Q, Matrix.one_apply, adj.ne, A, adjMatrix_apply, adj]
  let t (k : ℕ) := (A G ^ k).trace
  let s (k : ℕ) := (A G ^ k * Q G).trace
  have base (k : ℕ) :
      A G ^ (k+2) + A G ^ (k+1) + A G ^ k * Q G = 3 • A G ^ k + (4^k : ℕ) • J := by
    calc _ = A G ^ k * (A G ^ 2 + A G + Q G) := by
              rw [mul_add, mul_add, ← pow_add, ← pow_succ]
         _ = _ := by rw [hi, mul_add, Matrix.mul_smul, mul_one, ones G hd]
  have trJ : (J : Mat n).trace = n := by simp [J, Matrix.trace, Matrix.diag]
  have pure (k : ℕ) : t (k+2) + t (k+1) + s k = 3*t k + 4^k*n := by
    have h := congrArg Matrix.trace (base k)
    simp only [Matrix.trace_add, Matrix.trace_smul, trJ] at h
    simpa [t, s] using h
  have mixed (k : ℕ) : s (k+2) + s (k+1) + e*t k = 3*s k + 4^k*(e*n) := by
    have h := congrArg (fun M : Mat n => (M * Q G).trace) (base k)
    simp only [add_mul, Matrix.smul_mul, hJQ, Matrix.mul_assoc (A G ^ k) (Q G) (Q G),
      ← pow_two (Q G), hQQ, Matrix.mul_smul, mul_one, Matrix.trace_add, Matrix.trace_smul, trJ] at h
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
  have counts : t 5 = 612 ∨ t 5 = 576 := by
    rcases ord with h | h <;> norm_num [t0,t1,s0,s1,e,h] at p0 p1 p2 p3 m0 m1 <;> omega
  let f := Nat.castRingHom (ZMod 5)
  have mapped : (f.mapMatrix (A G) ^ 5).trace = f (t 5) := by
    rw [← map_pow]; exact (AddMonoidHom.map_trace f (A G ^ 5)).symm
  have tr0 : (f.mapMatrix (A G)).trace = 0 := by
    change ((A G).map f).trace = 0
    rw [← AddMonoidHom.map_trace, G.trace_adjMatrix ℕ, map_zero]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have frob := ZMod.trace_pow_card (p := 5) (f.mapMatrix (A G))
  rw [mapped, tr0, zero_pow (by decide : 5 ≠ 0)] at frob
  rcases counts with h | h <;> rw [h] at frob
  · exact residues.1 frob
  · exact residues.2 frob

/-- Robertson's lower bound, attained by the 19-vertex Robertson graph. -/
public theorem lower : Cage.LowerBound 4 5 19 := by
  intro n hn G hG
  classical
  have h17 : 17 ≤ n := by
    by_contra! h
    exact MooreBound.lower_4_5 n h G hG
  have hd (i : Fin n) : G.degree i = 4 := by
    rw [← hG.1 i, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact impossible G hd hG.2 (by omega)

end LeapsInBounds.Proofs.CageRobertson
