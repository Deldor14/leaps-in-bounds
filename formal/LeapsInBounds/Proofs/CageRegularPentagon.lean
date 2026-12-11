module

public import LeapsInBounds.Proofs.CageDecagon
import all LeapsInBounds.Proofs.CageDecagon
import LeapsInBounds.Proofs.CageMooreDiameter
import LeapsInBounds.Proofs.DegreeDiameterDamerellSpectral
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# The regular generalized pentagon obstruction

A regular graph of degree at least three cannot attain the Moore bound
in girth ten. This is the equal-parameter pentagon case of Feit and
Higman (1964). The radial walk recurrence gives an annihilating polynomial
of degree six. Rationality of the second trace forces the two irrational
values of the squared eigenvalues to have equal multiplicities.
-/

namespace LeapsInBounds.Proofs.CageRegularPentagon

open SimpleGraph Matrix Finset Polynomial
open CageDecagon (radial walk_count)

private lemma irrational_coefficient {r z : ℤ}
    (h : (r : ℝ) = (z : ℝ) * Real.sqrt 5) : z = 0 := by
  by_contra nz
  have irr : Irrational (Real.sqrt 5) := by
    simpa using irrational_sqrt_natCast_iff.mpr (Nat.prime_five.not_isSquare)
  apply irr
  refine ⟨(r : ℚ) / z, ?_⟩
  push_cast
  apply (div_eq_iff (by exact_mod_cast nz)).mpr
  simpa [mul_comm] using h

private lemma spectral_obstruction {n a : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (sym : B.IsHermitian)
    (poly : aeval B ((X ^ 2 - C ((a : ℝ) + 4) ^ 2) *
        (X ^ 4 - C (3 * ((a : ℝ) + 3)) * X ^ 2 + C ((a : ℝ) + 3) ^ 2)) = 0)
    (tr : (B ^ 2).trace = (n : ℝ) * (a + 4)) : False := by
  let d : ℤ := a + 4
  let q : ℤ := a + 3
  have sq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have values (i : Fin n) : ∃ m : ℕ, ∃ z : ℤ,
      2 * sym.eigenvalues i ^ 2 - 3 * (q : ℝ) =
        (m : ℝ) * (2 * (d : ℝ) ^ 2 - 3*q) + (z : ℝ) * Real.sqrt 5 := by
    have h := DegreeDiameterDamerell.eval_eigenvalue_eq_zero sym poly i
    let e := sym.eigenvalues i
    rw [eval_mul] at h
    change (X ^ 2 - C ((a : ℝ) + 4) ^ 2 : ℝ[X]).eval e *
      (X ^ 4 - C (3 * ((a : ℝ) + 3)) * X ^ 2 + C ((a : ℝ) + 3) ^ 2 : ℝ[X]).eval e = 0 at h
    simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X] at h
    rcases mul_eq_zero.mp h with top | root
    · refine ⟨1, 0, ?_⟩
      change 2 * e ^ 2 - _ = _
      simp [d, q]; linarith
    · have hq : (q : ℝ) = a + 3 := by simp [q]
      have prod : (2 * e^2 - 3*(q : ℝ) - q*Real.sqrt 5) *
          (2 * e^2 - 3*(q : ℝ) + q*Real.sqrt 5) = 0 := by
        rw [hq]
        linear_combination 4 * root - ((a : ℝ) + 3)^2 * sq5
      rcases mul_eq_zero.mp prod with pos | neg
      · exact ⟨0, q, by change 2 * e^2 - _ = _; simp; linarith⟩
      · exact ⟨0, -q, by change 2 * e^2 - _ = _; push_cast; linarith⟩
  choose m z hz using values
  let M := ∑ i, m i
  let Z := ∑ i, z i
  have squares : ∑ i, sym.eigenvalues i ^ 2 = (n : ℝ) * (d : ℝ) := by
    have h := DegreeDiameterDamerell.trace_aeval sym (X ^ 2)
    simpa [d, tr] using h.symm
  have eqn : ((2*(n : ℤ)*d - 3*n*q - (M : ℤ)*(2*d^2-3*q) : ℤ) : ℝ) =
      (Z : ℝ) * Real.sqrt 5 := by
    have sums := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ => hz i)
    simp only [sum_sub_distrib, ← mul_sum, squares, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_add_distrib, ← sum_mul] at sums
    push_cast
    simpa only [M, Z, Nat.cast_sum, Int.cast_sum] using (show
        2 * (n : ℝ) * d - 3*n*q - (∑ i, (m i : ℝ))*(2*(d : ℝ)^2-3*q) =
          (∑ i, (z i : ℝ)) * Real.sqrt 5 by linarith)
  have hz0 := irrational_coefficient eqn
  rw [hz0, Int.cast_zero, zero_mul] at eqn
  have eqint : 2*(n : ℤ)*d - 3*n*q - (M : ℤ)*(2*d^2-3*q) = 0 := by exact_mod_cast eqn
  have pos : (0 : ℤ) < 3*q - 2*d := by dsimp [d,q]; omega
  have nonneg : (0 : ℤ) ≤ 2*d^2-3*q := by dsimp [d,q]; nlinarith [sq_nonneg (a : ℤ)]
  have := mul_pos (show (0 : ℤ) < n by exact_mod_cast hn) pos
  have := mul_nonneg (Int.natCast_nonneg M) nonneg
  nlinarith

private lemma radial_poly (a j : ℕ) (hj : j ≤ 5) :
    (radial (a+4) 5 6 j : ℝ) - (((a : ℝ)+4)^2 + 3*(a+3)) * radial (a+4) 5 4 j +
    (3*(a+3)*(a+4)^2 + (a+3)^2 : ℝ) * radial (a+4) 5 2 j -
    ((a+4)^2*(a+3)^2 : ℝ) * radial (a+4) 5 0 j = 0 := by
  interval_cases j <;> norm_num [radial] <;> ring

/-- In the regular case, finite thick generalized pentagons do not
exist: equality in the Moore bound of girth ten is impossible. -/
public theorem no_moore {d n : ℕ} (hd : 3 ≤ d)
    (ord : n = 2 * (1 + (d - 1) * ∑ j ∈ range 4, (d - 1) ^ j))
    (G : SimpleGraph (Fin n)) (regular : Cage.IsRegularOfGirth G d 10) : False := by
  classical
  by_cases three : d = 3
  · subst d
    exact CageDecagon.lower_3_10 n (ord.trans_lt (by decide)) G regular
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, d = a+4 := ⟨d-4, by omega⟩
  have reg (v : Fin n) : G.degree v = a+4 := by
    rw [← regular.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have size : Fintype.card (Fin n) = _ := (Fintype.card_fin n).trans ord
  have hg : G.egirth = 2 * (5 : ℕ∞) := regular.2
  let f := Nat.castRingHom ℝ
  let B := f.mapMatrix (G.adjMatrix ℕ)
  have sym : B.IsHermitian := by
    apply IsHermitian.ext; intro i j
    change (↑(G.adjMatrix ℕ j i) : ℝ) = ↑(G.adjMatrix ℕ i j)
    exact_mod_cast (G.isSymm_adjMatrix (α := ℕ)).apply i j
  have val (t : ℕ) (u v : Fin n) :
      (B ^ t) u v = (radial (a+4) 5 t (G.dist u v) : ℝ) := by
    change (f.mapMatrix (G.adjMatrix ℕ) ^ t) u v = _
    rw [← map_pow]
    change (↑((G.adjMatrix ℕ ^ t) u v) : ℝ) = _
    exact_mod_cast walk_count G reg (by omega) (by decide) hg ord t u v
  apply spectral_obstruction (a := a) (by omega) sym
  · let D : ℝ := a+4
    let Q : ℝ := a+3
    have expand : (X^2-C D^2) * (X^4-C (3*Q)*X^2+C Q^2) =
        X^6 - C (D^2+3*Q)*X^4 + C (3*Q*D^2+Q^2)*X^2 - C (D^2*Q^2)*X^0 := by
      simp only [map_add, map_mul, map_pow]; ring
    have term (r : ℝ) (i : ℕ) : aeval B (C r * X ^ i) = r • B ^ i := by
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, one_mul]
    rw [expand, map_sub, map_add, map_sub, term, term, term, map_pow, aeval_X]
    ext u v
    have pos : 0 < G.degree u := by rw [reg]; omega
    obtain ⟨w, hw⟩ := card_pos.mp pos
    have edge := CageEvenLayers.edge_distances reg (by decide : 2 ≤ 5) hg size
      ((G.mem_neighborFinset u w).mp hw) v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, val,
      Matrix.zero_apply]
    have bound : G.dist u v ≤ 5 := by omega
    exact radial_poly a (G.dist u v) bound
  · norm_num [Matrix.trace, Matrix.diag, val, radial]
    ring

/-- For degree five the Moore order is 682. Odd regular degree also
excludes order 683. -/
public theorem lower_5_10 : Cage.LowerBound 5 10 684 := by
  apply CageMooreDiameter.round_odd (by decide : Odd 5) (by decide : Odd 683)
  intro n hn G hG
  by_cases small : n < 682
  · exact MooreBound.lower_5_10 n small G hG
  · exact no_moore (by decide : 3 ≤ 5) ((show n = 682 by omega).trans (by decide)) G hG

end LeapsInBounds.Proofs.CageRegularPentagon
