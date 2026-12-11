module

public import LeapsInBounds.Proofs.CageDecagon
import all LeapsInBounds.Proofs.CageDecagon
import LeapsInBounds.Proofs.CageMooreDiameter
import LeapsInBounds.Proofs.DegreeDiameterDamerellSpectral
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# No regular generalized octagons

The Feit–Higman octagon condition rules out equal thick parameters.
At the putative Moore order, the squared adjacency eigenvalues are
`0, 2q, d², (2±√2)q`, where `q=d-1`. A polynomial that vanishes on the
rational values and takes opposite irrational values on the conjugate
pair must have trace zero. The radial walk counts give a negative trace.
-/

namespace LeapsInBounds.Proofs.CageRegularOctagon

open SimpleGraph Matrix Finset Polynomial
open CageDecagon (radial walk_count)

private noncomputable def poly : List ℝ → ℕ → ℝ[X]
  | [], _ => 0
  | c::cs, i => C c * X^i + poly cs (i+1)

private noncomputable def moment (d j : ℕ) : List ℝ → ℕ → ℝ
  | [], _ => 0
  | c::cs, i => c * radial d 8 (2*i) j + moment d j cs (i+1)

private lemma entry {n d : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) (j : ℕ)
    (val : ∀ i, (B^i) u v = (radial d 8 (2*i) j : ℝ)) (cs : List ℝ) (i : ℕ) :
    (aeval B (poly cs i)) u v = moment d j cs i := by
  induction cs generalizing i with
  | nil => simp [poly, moment]
  | cons c cs ih =>
    rw [poly, map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, one_mul, Matrix.add_apply, Matrix.smul_apply, val, ih]
    rfl

private noncomputable def rationalPart (D q : ℝ) : ℝ[X] :=
  X * (X-C (2*q)) * (X-C D)

private noncomputable def annihilator (D q : ℝ) : ℝ[X] :=
  rationalPart D q * (X^2-C (4*q)*X+C (2*q^2))

private noncomputable def weight (D q : ℝ) : ℝ[X] :=
  rationalPart D q * (C (D-4*q)*X + C (14*q^2-4*D*q))

private noncomputable def annCoeffs (D q : ℝ) : List ℝ :=
  [0, 4*q^3*D, -(4*q^3+10*q^2*D), 10*q^2+6*q*D, -(6*q+D), 1]

private noncomputable def weightCoeffs (D q : ℝ) : List ℝ :=
  let a := D-4*q
  let b := 14*q^2-4*D*q
  [0, 2*q*D*b, 2*q*D*a-(D+2*q)*b, b-(D+2*q)*a, a]

private lemma ann_expand (D q : ℝ) : annihilator D q = poly (annCoeffs D q) 0 := by
  simp only [annihilator, rationalPart, poly, annCoeffs, map_add, map_mul, map_pow,
    map_neg, map_zero, map_one, map_ofNat]; ring

private lemma weight_expand (D q : ℝ) : weight D q = poly (weightCoeffs D q) 0 := by
  simp only [weight, rationalPart, poly, weightCoeffs, map_add, map_sub, map_mul, map_pow,
    map_zero, map_ofNat]; ring

set_option maxHeartbeats 900000 in
private lemma ann_entry (a j : ℕ) (hj : j ≤ 8) :
    moment (a+3) j (annCoeffs (((a : ℝ)+3)^2) (a+2)) 0 = 0 := by
  interval_cases j <;> norm_num [annCoeffs, moment, radial] <;> ring

private lemma weight_diag (a : ℕ) :
    moment (a+3) 0 (weightCoeffs (((a : ℝ)+3)^2) (a+2)) 0 =
      -((a+3)*(a+1)^2*(a+2)^4 : ℝ) := by
  norm_num [weightCoeffs, moment, radial]; ring

private lemma signed_weight (D q : ℤ) (x : ℝ) (hx : (annihilator D q).eval x = 0) :
    ∃ z : ℤ, (weight D q).eval x = (z : ℝ) * Real.sqrt 2 := by
  simp only [annihilator, eval_mul] at hx
  rcases mul_eq_zero.mp hx with hz | h
  · exact ⟨0, by simp only [weight, eval_mul, hz, zero_mul, Int.cast_zero]⟩
  · simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X] at h
    have sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have split : (x-(2+Real.sqrt 2)*q) * (x-(2-Real.sqrt 2)*q) = 0 := by
      linear_combination h - (q : ℝ)^2*sq
    let c : ℤ := 2*q^3*(D^2-4*D*q+2*q^2)
    rcases mul_eq_zero.mp split with pos | neg
    · refine ⟨c, ?_⟩
      rw [sub_eq_zero.mp pos]
      simp only [weight, rationalPart, eval_mul, eval_sub, eval_add, eval_C, eval_X]
      dsimp [c]; push_cast
      ring_nf
      simp only [show Real.sqrt 2 ^ 4 = 4 by nlinarith [sq], show Real.sqrt 2 ^ 3 =
        2*Real.sqrt 2 by rw [pow_succ, sq], sq]
      ring
    · refine ⟨-c, ?_⟩
      rw [sub_eq_zero.mp neg]
      simp only [weight, rationalPart, eval_mul, eval_sub, eval_add, eval_C, eval_X]
      dsimp [c]; push_cast
      ring_nf
      simp only [show Real.sqrt 2 ^ 4 = 4 by nlinarith [sq], show Real.sqrt 2 ^ 3 =
        2*Real.sqrt 2 by rw [pow_succ, sq], sq]
      ring

private lemma zero_of_integer_trace {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    {D q v : ℤ} (ann : aeval B (annihilator D q) = 0)
    (tr : (aeval B (weight D q)).trace = (v : ℝ)) : v = 0 := by
  have signed (i : Fin n) : ∃ z : ℤ, (weight D q).eval (hB.eigenvalues i) =
      (z : ℝ) * Real.sqrt 2 := signed_weight D q _
        (DegreeDiameterDamerell.eval_eigenvalue_eq_zero hB ann i)
  choose z hz using signed
  have sum : (v : ℝ) = ((∑ i, z i : ℤ) : ℝ) * Real.sqrt 2 := by
    rw [← tr, DegreeDiameterDamerell.trace_aeval hB]
    simp [hz, Finset.sum_mul]
  by_cases zero : ∑ i, z i = 0
  · rw [zero, Int.cast_zero, zero_mul] at sum; exact_mod_cast sum
  · exfalso
    apply irrational_sqrt_two
    refine ⟨(v : ℚ) / (∑ i, z i : ℤ), ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast zero)).mpr
    simpa [mul_comm] using sum

/-- In every regular degree at least three, girth sixteen excludes
equality in the even Moore bound. -/
public theorem no_moore {d n : ℕ} (hd : 3 ≤ d)
    (ord : n = 2 * (1 + (d - 1) * ∑ j ∈ range 7, (d - 1) ^ j))
    (G : SimpleGraph (Fin n)) (regular : Cage.IsRegularOfGirth G d 16) : False := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, d = a+3 := ⟨d-3, by omega⟩
  have reg (v : Fin n) : G.degree v = a+3 := by
    rw [← regular.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have size : Fintype.card (Fin n) = _ := (Fintype.card_fin n).trans ord
  have hg : G.egirth = 2 * (8 : ℕ∞) := regular.2
  let f := Nat.castRingHom ℝ
  let A := f.mapMatrix (G.adjMatrix ℕ)
  let B := A^2
  let D : ℤ := ((a : ℤ)+3)^2
  let q : ℤ := a+2
  have sym : A.IsHermitian := by
    apply IsHermitian.ext; intro i j
    change (↑(G.adjMatrix ℕ j i) : ℝ) = ↑(G.adjMatrix ℕ i j)
    exact_mod_cast (G.isSymm_adjMatrix (α := ℕ)).apply i j
  have val (u v : Fin n) (t : ℕ) :
      (B^t) u v = (radial (a+3) 8 (2*t) (G.dist u v) : ℝ) := by
    change ((f.mapMatrix (G.adjMatrix ℕ) ^ 2) ^ t) u v = _
    rw [← pow_mul, ← map_pow]
    change (↑((G.adjMatrix ℕ ^ (2*t)) u v) : ℝ) = _
    exact_mod_cast walk_count G reg (by omega) (by decide) hg ord (2*t) u v
  have ann : aeval B (annihilator D q) = 0 := by
    ext u v
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < G.degree u by rw [reg]; omega)
    have edge := CageEvenLayers.edge_distances reg (by decide : 2 ≤ 8) hg size
      ((G.mem_neighborFinset u w).mp hw) v
    have bound : G.dist u v ≤ 8 := by omega
    rw [ann_expand, entry B u v _ (val u v)]
    simpa [D, q] using ann_entry a _ bound
  let v : ℤ := -(n * (a+3) * ((a : ℤ)+1)^2 * (a+2)^4)
  have diag (i : Fin n) : (aeval B (weight D q)) i i = -((a+3)*(a+1)^2*(a+2)^4 : ℝ) := by
    rw [weight_expand, entry B i i _ (val i i), dist_self]
    simpa [D, q] using weight_diag a
  have tr : (aeval B (weight D q)).trace = (v : ℝ) := by
    simp [Matrix.trace, Matrix.diag, diag, v]; ring
  have zero := zero_of_integer_trace (B := B) (sym.pow 2) ann tr
  have hn : 0 < n := by omega
  have negative : v < 0 := by apply neg_neg_of_pos; positivity
  omega

public theorem lower_3_16 : Cage.LowerBound 3 16 512 := by
  apply CageMooreDiameter.round_odd (by decide : Odd 3) (by decide : Odd 511)
  intro n hn G hG
  by_cases small : n < 510
  · exact MooreBound.lower_3_16 n small G hG
  · exact no_moore (by decide : 3 ≤ 3) ((show n = 510 by omega).trans (by decide)) G hG

end LeapsInBounds.Proofs.CageRegularOctagon
