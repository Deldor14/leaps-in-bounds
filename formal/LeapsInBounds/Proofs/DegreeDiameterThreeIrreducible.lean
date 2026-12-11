module

public import LeapsInBounds.Proofs.DegreeDiameterDamerell
import LeapsInBounds.Proofs.DegreeDiameterMoore
import LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import LeapsInBounds.Proofs.DegreeDiameterDamerellSpectral
import all LeapsInBounds.Proofs.DegreeDiameterMoorePoly
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic

/-!
# Moore graphs of diameter three

For `q=d-1` the nonprincipal Moore polynomial is
`F(x)=x³+x²-2qx-q`. A rational root must be an integer `r`, but then
`2r+1` divides one. Applying the multiplicity relation to a real root
of this irreducible cubic gives a quadratic relation. Its linear and
quadratic coefficients cannot both vanish when `d ≥ 3`.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterThreeIrreducible

open SimpleGraph Matrix Finset Polynomial
open DegreeDiameterDamerell

private noncomputable def F {R : Type*} [CommRing R] (q : R) : R[X] :=
  X^3 + X^2 - C (2*q)*X - C q

private theorem irreducible {q : ℕ} (hq : 0 < q) : Irreducible (F (q : ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (F (q : ℚ)).natDegree = 3 := by unfold F; compute_degree!
    simp [h]
  · intro l hl
    change (F (q : ℚ)).eval l = 0 at hl
    simp [F] at hl
    have mon : (F (q : ℤ)).Monic := by unfold F; monicity!
    have root : aeval l (F (q : ℤ)) = 0 := by
      simpa only [F, map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X,
        eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, map_ofNat, map_natCast] using hl
    obtain ⟨r, hr, -⟩ := exists_integer_of_is_root_of_monic mon root
    change l = (r : ℚ) at hr
    rw [hr] at hl
    have eq : r^3+r^2-2*(q : ℤ)*r-q = 0 := by exact_mod_cast hl
    let s := 2*r+1
    have unit : s * (8*(q : ℤ)-s^2+s+1) = 1 := by dsimp [s]; linear_combination -8 * eq
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ unit) with h | h <;> dsimp [s] at h
    · have : r = 0 := by omega
      subst r; simp at eq; omega
    · have : r = -1 := by omega
      subst r; norm_num at eq; omega

private theorem quadratic_coefficients {q : ℕ} (hq : 0 < q) {l : ℝ}
    (hl : aeval l (F (q : ℚ)) = 0) {a b c : ℚ}
    (zero : (a : ℝ)*l^2 + b*l + c = 0) : a = 0 ∧ b = 0 := by
  let P : ℚ[X] := C a*X^2 + C b*X + C c
  have root : aeval l P = 0 := by simpa [P] using zero
  have dvd : F (q : ℚ) ∣ P := by
    by_contra h
    obtain ⟨u,v,bez⟩ := (irreducible hq).coprime_iff_not_dvd.mpr h
    have := congrArg (aeval l) bez
    simp only [map_add, map_mul, hl, root, mul_zero, add_zero, map_one] at this
    exact zero_ne_one this
  have poly_zero : P = 0 := by
    by_contra h
    have low : 3 ≤ P.natDegree := by
      have hdeg : (F (q : ℚ)).natDegree = 3 := by unfold F; compute_degree!
      simpa only [← hdeg] using natDegree_le_of_dvd dvd h
    have high : P.natDegree ≤ 2 := by dsimp [P]; compute_degree!
    omega
  constructor
  · have := congrArg (fun p : ℚ[X] => p.coeff 2) poly_zero
    simpa [P, coeff_add, coeff_C_mul, coeff_X_pow] using this
  · have := congrArg (fun p : ℚ[X] => p.coeff 1) poly_zero
    simpa [P, coeff_add, coeff_C_mul, coeff_X_pow] using this

private def co (q : ℝ) : ℕ → ℝ
  | 0 => -q
  | 1 => -(2*q)
  | 2 | 3 => 1
  | _ => 0

private lemma spectral {n a : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (sym : A.IsHermitian) (ann : aeval A ((X - C ((a : ℝ)+3)) * F ((a : ℝ)+2)) = 0)
    (t1 : A.trace = 0) (t2 : (A^2).trace = n*((a : ℝ)+3)) (t3 : (A^3).trace = 0) : False := by
  let d : ℕ := a+3
  let q : ℕ := a+2
  obtain ⟨l,-,hr⟩ := exists_root_between (F (q : ℝ)) (a := -1) (b := 0)
    (by norm_num) (by simp [F, q]; nlinarith [sq_nonneg (a : ℝ)])
  have root : l^3+l^2-2*(q : ℝ)*l-q = 0 := by simpa [F] using hr
  have sum_poly : ∑ i ∈ range (3+1), C (co q i) * X^i = F (q : ℝ) := by
    norm_num [sum_range_succ, F, co]; ring
  have ann' : aeval A ((X - C (d : ℝ)) * ∑ i ∈ range (3+1), C (co q i)*X^i) = 0 := by
    rw [sum_poly]; simpa [q,d] using ann
  have sum_root : ∑ i ∈ range (3+1), co q i * l^i = 0 := by
    norm_num [sum_range_succ, co]; linarith
  obtain ⟨m, hm⟩ := multiplicity_relation sym (d : ℝ) (co q) 3 ann' l sum_root
  have t2' : (A^2).trace = (n : ℝ)*d := by simpa [d] using t2
  norm_num [sum_range_succ, co, t1, t2', t3] at hm
  let u : ℚ := n*d-(m : ℚ)*(3*d+1)
  let v : ℚ := (m : ℚ)*(4*q-2*d)
  let w : ℚ := (m : ℚ)*q*(3+2*d)-(n : ℚ)*d*q
  have quad : (u : ℝ)*l^2 + v*l + w = 0 := by
    dsimp [u,v,w]; push_cast
    have rel : (d : ℝ) = q+1 := by simp [d,q]; ring
    rw [rel] at hm ⊢
    linear_combination hm - 3*(m : ℝ)*root
  have ratroot : aeval l (F (q : ℚ)) = 0 := by simpa [F] using root
  obtain ⟨hu,hv⟩ := quadratic_coefficients (q := q) (by dsimp [q]; omega) ratroot quad
  have pos : 0 < 4*(q : ℚ)-2*d := by simp [d,q]; linarith
  have mzero : (m : ℚ) = 0 := (mul_eq_zero.mp hv).resolve_right (ne_of_gt pos)
  have nd : (n : ℚ)*d = 0 := by simpa [u, mzero] using hu
  have : 0 < (n : ℚ)*d := by dsimp [d]; positivity
  linarith

/-- No Moore graph of diameter three has degree at least three. -/
public theorem upper {d : ℕ} (hd : 3 ≤ d) :
    DegreeDiameter.UpperBound d 3 (d * ∑ j ∈ range 3, (d-1)^j) := by
  intro n G spec
  classical
  have moore := DegreeDiameterMoore.upper d 3 n G spec
  by_contra! h
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have card : Fintype.card (Fin n) = 1 + d * ∑ j ∈ range 3, (d-1)^j := by
    rw [Fintype.card_fin]; omega
  have deg (i : Fin n) : G.degree i ≤ d := by
    refine le_trans (le_of_eq ?_) (spec.1 i)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have conn : G.Connected := ⟨fun u v => (spec.2 u v).choose.reachable⟩
  have diam (u v : Fin n) : G.dist u v ≤ 3 := by
    obtain ⟨p,hp⟩ := spec.2 u v
    exact (dist_le p).trans hp
  have ann := aeval_moore_poly conn deg diam card (by omega) (by decide)
  have tr (t : ℕ) (ht : t ≤ 3) := trace_adj_pow conn deg diam card (by omega) ht
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, d = a+3 := ⟨d-3, by omega⟩
  have eq : ∑ i ∈ range (3+1), Gp (a+3) i = F ((a : ℝ)+2) := by
    norm_num [sum_range_succ, Gp, wt, F, map_ofNat]; ring
  rw [eq] at ann
  apply spectral (a := a) hn (G.isHermitian_adjMatrix ℝ)
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using ann) (G.trace_adjMatrix ℝ)
  · simpa [cf, wt, shift] using tr 2 (by decide)
  · simpa [cf, wt, shift] using tr 3 (by decide)

public theorem upper_4_3 : DegreeDiameter.UpperBound 4 3 52 :=
  upper (d := 4) (by decide)

end LeapsInBounds.Proofs.DegreeDiameterThreeIrreducible
