module

public import LeapsInBounds.Statements.LineArrangement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace LeapsInBounds.Proofs.AffineLineTriangle

open LineArrangement Matrix
open scoped Matrix

private noncomputable def valAt (l : Line) (p : ℝ × ℝ) : ℝ :=
  l.a * p.1 + l.b * p.2 - l.c

private theorem side_zero (l : Line) (p : ℝ × ℝ) :
    l.side p = 0 ↔ valAt l p = 0 := sign_eq_zero_iff

private theorem vertices (A : Arrangement 3) (h : A.IsGeneral) :
    ∃ v : Fin 3 → ℝ × ℝ, (∀ i, valAt (A.line i) (v i) ≠ 0) ∧
      ∀ i j, i ≠ j → valAt (A.line j) (v i) = 0 := by
  obtain ⟨p, hp₁, hp₂⟩ := h.1 1 2 (by decide)
  obtain ⟨q, hq₀, hq₂⟩ := h.1 0 2 (by decide)
  obtain ⟨r, hr₀, hr₁⟩ := h.1 0 1 (by decide)
  have hn := h.2 0 1 2 (by decide) (by decide) (by decide)
  have hp₀ : (A.line 0).side p ≠ 0 := fun e => hn ⟨p, e, hp₁, hp₂⟩
  have hq₁ : (A.line 1).side q ≠ 0 := fun e => hn ⟨q, hq₀, e, hq₂⟩
  have hr₂ : (A.line 2).side r ≠ 0 := fun e => hn ⟨r, hr₀, hr₁, e⟩
  simp only [ne_eq, side_zero] at hp₀ hp₁ hp₂ hq₀ hq₁ hq₂ hr₀ hr₁ hr₂
  refine ⟨![p,q,r], ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption

private def row (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, 1]

/-- After reversing some sides, the covectors of a triangle are exactly
the signs of triples of barycentric coordinates whose sum is one. -/
public theorem covectors_barycentric (A : Arrangement 3) (h : A.IsGeneral) :
    ∃ e : Fin 3 → SignType, (∀ i, e i ≠ 0) ∧
      A.covectors = (fun (w : Fin 3 → ℝ) i => e i * SignType.sign (w i)) ''
        {w | ∑ i, w i = 1} := by
  obtain ⟨v, hd, hoff⟩ := vertices A h
  let d (i : Fin 3) := valAt (A.line i) (v i)
  let X : Matrix (Fin 3) (Fin 3) ℝ := fun i => row (v i)
  let S : Matrix (Fin 3) (Fin 3) ℝ := fun k i =>
    ![(A.line i).a, (A.line i).b, -(A.line i).c] k / d i
  have calcRow (p : ℝ × ℝ) (i : Fin 3) :
      (row p ᵥ* S) i = valAt (A.line i) p / d i := by
    simp [row, S, vecMul, dotProduct, Fin.sum_univ_three, valAt]
    ring
  have hXS : X * S = 1 := by
    ext i j
    change (row (v i) ᵥ* S) j = _
    rw [calcRow, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp [d, hd]
    · simp [hij, hoff i j hij]
  have hSX : S * X = 1 := mul_eq_one_comm.mp hXS
  have last (w : Fin 3 → ℝ) : (w ᵥ* X) 2 = ∑ i, w i := by
    simp [vecMul, dotProduct, X, row]
  have side (p : ℝ × ℝ) (i : Fin 3) :
      (A.line i).side p = SignType.sign (d i) * SignType.sign ((row p ᵥ* S) i) := by
    change SignType.sign (valAt _ _) = _
    rw [← sign_mul, calcRow, ← mul_div_assoc, mul_div_cancel_left₀ _ (hd i)]
  refine ⟨fun i => SignType.sign (d i), fun i => sign_ne_zero.mpr (hd i), ?_⟩
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨row p ᵥ* S, ?_, funext fun i => (side p i).symm⟩
    change ∑ i, (row p ᵥ* S) i = 1
    rw [← last, vecMul_vecMul, hSX, vecMul_one]
    rfl
  · rintro ⟨w, hw, rfl⟩
    let p : ℝ × ℝ := ((w ᵥ* X) 0, (w ᵥ* X) 1)
    have hp : row p = w ᵥ* X := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact (last w |>.trans hw).symm
    refine ⟨p, funext fun i => ?_⟩
    change (A.line i).side p = SignType.sign (d i) * SignType.sign (w i)
    rw [side, hp, vecMul_vecMul, hXS, vecMul_one]

private theorem orientation (a b s : SignType) (ha : a ≠ 0) :
    (b * a) * (a * s) = b * s := by
  cases a <;> cases b <;> cases s <;> first | rfl | exact (ha rfl).elim

public theorem upper : GeneralUpperBound 3 1 := by
  intro A h
  obtain ⟨a, ha, eA⟩ := covectors_barycentric (A 0) (h 0)
  obtain ⟨b, hb, eB⟩ := covectors_barycentric (A 1) (h 1)
  refine ⟨0, 1, by decide, Equiv.refl _, fun i => b i * a i,
    fun i => mul_ne_zero (hb i) (ha i), ?_⟩
  rw [eA, eB, Set.image_image]
  congr 1
  funext w i
  exact (orientation (a i) (b i) (SignType.sign (w i)) (ha i)).symm

end LeapsInBounds.Proofs.AffineLineTriangle
