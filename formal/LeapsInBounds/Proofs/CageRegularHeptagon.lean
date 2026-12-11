module

public import LeapsInBounds.Proofs.CageRationalSpectrum
public import LeapsInBounds.Proofs.CageDecagon
import all LeapsInBounds.Proofs.CageDecagon
import LeapsInBounds.Proofs.CageMooreDiameter
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-!
# No regular generalized heptagons

For girth fourteen the squared adjacency eigenvalues at Moore equality
obey a linear factor and an irreducible cubic over the rationals. The
average eigenvalue required by either factor exceeds the actual average,
which is the degree. This gives the regular heptagon case of Feit–Higman.
-/

namespace LeapsInBounds.Proofs.CageRegularHeptagon

open SimpleGraph Matrix Finset Polynomial
open CageDecagon (radial walk_count)

private noncomputable def cubic (q : ℚ) : ℚ[X] :=
  X^3 - C (5*q)*X^2 + C (6*q^2)*X - C (q^3)

private lemma unit_cubic_no_root (r : ℚ) (hr : r^3 - 5*r^2 + 6*r - 1 = 0) : False := by
  let F : ℤ[X] := X^3 - C 5*X^2 + C 6*X - 1
  have mon : F.Monic := by dsimp [F]; monicity!
  have root : aeval r F = 0 := by
    change aeval r (X^3 - C (5 : ℤ)*X^2 + C 6*X - 1) = _
    simpa only [map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, map_one,
      map_ofNat, eq_intCast, Int.cast_ofNat] using hr
  obtain ⟨z, hz, hzdiv⟩ := exists_integer_of_is_root_of_monic mon root
  have zdiv : z ∣ (1 : ℤ) := by
    simpa [F, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul] using hzdiv
  rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr zdiv) with zp | zp <;>
    rw [hz, zp] at hr <;> norm_num at hr

private theorem cubic_irreducible {q : ℚ} (hq : q ≠ 0) : Irreducible (cubic q) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (cubic q).natDegree = 3 := by unfold cubic; compute_degree!
    simp [deg]
  · intro x hx
    change (cubic q).eval x = 0 at hx
    simp [cubic] at hx
    apply unit_cubic_no_root (x/q)
    field_simp
    linear_combination hx

private theorem radial_poly (a j : ℕ) (hj : j ≤ 7) :
    (radial (a+3) 7 8 j : ℚ) - (((a : ℚ)+3)^2 + 5*(a+2)) * radial (a+3) 7 6 j +
    (5*(a+2)*(a+3)^2 + 6*(a+2)^2 : ℚ) * radial (a+3) 7 4 j -
    (6*(a+2)^2*(a+3)^2 + (a+2)^3 : ℚ) * radial (a+3) 7 2 j +
    ((a+3)^2*(a+2)^3 : ℚ) * radial (a+3) 7 0 j = 0 := by
  interval_cases j <;> norm_num [radial] <;> ring

set_option maxHeartbeats 600000 in
/-- In every regular degree at least three, girth fourteen excludes
equality in the even Moore bound. -/
public theorem no_moore {d n : ℕ} (hd : 3 ≤ d)
    (ord : n = 2 * (1 + (d - 1) * ∑ j ∈ range 6, (d - 1) ^ j))
    (G : SimpleGraph (Fin n)) (regular : Cage.IsRegularOfGirth G d 14) : False := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, d = a+3 := ⟨d-3, by omega⟩
  have reg (v : Fin n) : G.degree v = a+3 := by
    rw [← regular.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have size : Fintype.card (Fin n) = _ := (Fintype.card_fin n).trans ord
  have hg : G.egirth = 2 * (7 : ℕ∞) := regular.2
  let f := Nat.castRingHom ℚ
  let A := f.mapMatrix (G.adjMatrix ℕ)
  let B := A^2
  let D : ℚ := a+3
  let Q : ℚ := a+2
  let p : ℚ[X] := X - C (D^2)
  have val (t : ℕ) (u v : Fin n) : (B ^ t) u v = (radial (a+3) 7 (2*t) (G.dist u v) : ℚ) := by
    change ((f.mapMatrix (G.adjMatrix ℕ) ^ 2) ^ t) u v = _
    rw [← pow_mul, ← map_pow]
    change (↑((G.adjMatrix ℕ ^ (2*t)) u v) : ℚ) = _
    exact_mod_cast walk_count G reg (by omega) (by decide) hg ord (2*t) u v
  have ann : aeval B (p * cubic Q) = 0 := by
    have expand : p * cubic Q = X^4 - C (D^2+5*Q)*X^3 +
        C (5*Q*D^2+6*Q^2)*X^2 - C (6*Q^2*D^2+Q^3)*X^1 + C (D^2*Q^3)*X^0 := by
      simp only [p, cubic, map_add, map_mul, map_pow]; ring
    have term (r : ℚ) (i : ℕ) : aeval B (C r * X^i) = r • B^i := by
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, one_mul]
    rw [expand, map_add, map_sub, map_add, map_sub, term, term, term, term, map_pow, aeval_X]
    ext u v
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < G.degree u by rw [reg]; omega)
    have edge := CageEvenLayers.edge_distances reg (by decide : 2 ≤ 7) hg size
      ((G.mem_neighborFinset u w).mp hw) v
    have bound : G.dist u v ≤ 7 := by omega
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, val,
      Matrix.zero_apply]
    exact radial_poly a _ bound
  have tr : B.trace = (n : ℚ) * D := by
    have diag (i : Fin n) : B i i = D := by
      have h := val 1 i i
      simpa [radial, D] using h
    simp [Matrix.trace, Matrix.diag, diag]
  have cm : (cubic Q).Monic := by unfold cubic; monicity!
  obtain ⟨i,j,hdeg,ht⟩ := CageRationalSpectrum.degree_trace B p (cubic Q)
    (monic_X_sub_C _) cm (irreducible_X_sub_C _) (cubic_irreducible (by dsimp [Q]; positivity)) ann
  have dq : (cubic Q).natDegree = 3 := by unfold cubic; compute_degree!
  have dp : p.natDegree = 1 := natDegree_X_sub_C _
  have cq : (cubic Q).nextCoeff = -(5*Q) := by
    rw [nextCoeff, dq]
    norm_num only [cubic, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simp
  have cp : p.nextCoeff = -(D^2) := by
    rw [nextCoeff, dp]; norm_num only [p, coeff_sub, coeff_X, coeff_C]; simp
  rw [dq, dp, Nat.mul_one] at hdeg
  rw [tr, cp, cq] at ht
  have hi : (0 : ℚ) ≤ (i : ℚ) * (D^2-D-1) := by
    apply mul_nonneg (by positivity)
    dsimp [D]; nlinarith [sq_nonneg (a : ℚ)]
  have hj : (0 : ℚ) ≤ (j : ℚ) * (5*Q-3*D-1) := by
    apply mul_nonneg (by positivity)
    dsimp [D,Q]; linarith
  have hdeg' : (n : ℚ) = i + j*3 := by exact_mod_cast hdeg
  have hn : 0 < n := by omega
  have nz : 0 < (i : ℚ) + j := by exact_mod_cast (show 0 < i+j by omega)
  rw [hdeg'] at ht
  linarith

public theorem lower_3_14 : Cage.LowerBound 3 14 256 := by
  apply CageMooreDiameter.round_odd (by decide : Odd 3) (by decide : Odd 255)
  intro n hn G hG
  by_cases small : n < 254
  · exact MooreBound.lower_3_14 n small G hG
  · exact no_moore (by decide : 3 ≤ 3) ((show n = 254 by omega).trans (by decide)) G hG

end LeapsInBounds.Proofs.CageRegularHeptagon
