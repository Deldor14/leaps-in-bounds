module

public import LeapsInBounds.Proofs.AffineLinePair
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace LeapsInBounds.Proofs.AffineLineParallel

open LineArrangement

private noncomputable def eval (l : Line) (p : ℝ × ℝ) : ℝ :=
  l.a * p.1 + l.b * p.2 - l.c

private theorem side_zero (l : Line) (p : ℝ × ℝ) : l.side p = 0 ↔ eval l p = 0 :=
  sign_eq_zero_iff

private def shift (p u v : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  (p.1 + s * (v.1 - u.1), p.2 + s * (v.2 - u.2))

private theorem eval_shift (l : Line) (p u v : ℝ × ℝ) (s : ℝ) :
    eval l (shift p u v s) = eval l p + s * (eval l v - eval l u) := by
  unfold eval shift
  ring

private def Meets (A : Arrangement 2) : Prop :=
  ∃ p, (A.line 0).side p = 0 ∧ (A.line 1).side p = 0

/-- If two lines are disjoint, the second affine equation is constant on the first line. -/
private theorem constant_on_line (A : Arrangement 2) (h : ¬ Meets A)
    {u w : ℝ × ℝ} (hu : eval (A.line 0) u = 0) (hw : eval (A.line 0) w = 0) :
    eval (A.line 1) w = eval (A.line 1) u := by
  by_contra hn
  have hd := sub_ne_zero.mpr hn
  let t := -eval (A.line 1) u / (eval (A.line 1) w - eval (A.line 1) u)
  apply h
  refine ⟨shift u u w t, (side_zero _ _).mpr ?_, (side_zero _ _).mpr ?_⟩
  · simp [eval_shift, hu, hw]
  · simp [eval_shift, t, hd]

/-- Up to independently reversing the sides, the two signs are those of
`t` and `1 - t` for a single real parameter. -/
public theorem covectors_of_parallel (A : Arrangement 2)
    (h : ¬∃ p, (A.line 0).side p = 0 ∧ (A.line 1).side p = 0) :
    ∃ e : Fin 2 → SignType, (∀ i, e i ≠ 0) ∧
      A.covectors = Set.range (fun (t : ℝ) i => e i * SignType.sign (![t, 1 - t] i)) := by
  obtain ⟨u, hu₀, hu₁⟩ := A.distinct 0 1 (by decide)
  obtain ⟨v, hv₁, hv₀⟩ := A.distinct 1 0 (by decide)
  simp only [ne_eq, side_zero] at hu₀ hu₁ hv₀ hv₁
  let a := eval (A.line 0) v
  let b := eval (A.line 1) u
  let coord (p : ℝ × ℝ) := eval (A.line 0) p / a
  have first (p) : eval (A.line 0) p = a * coord p := by
    simp [coord, a, ← mul_div_assoc, hv₀]
  have second (p) : eval (A.line 1) p = b * (1 - coord p) := by
    let w := shift p u v (-coord p)
    have hw : eval (A.line 0) w = 0 := by
      rw [eval_shift, hu₀, sub_zero, first p]
      change a * coord p + -coord p * a = 0
      ring
    have eq := constant_on_line A h hu₀ hw
    rw [eval_shift, hv₁, zero_sub, neg_mul_neg] at eq
    change eval (A.line 1) p + coord p * b = b at eq
    linear_combination eq
  let e : Fin 2 → SignType := ![SignType.sign a, SignType.sign b]
  have side (p) (i : Fin 2) :
      (A.line i).side p = e i * SignType.sign (![coord p, 1 - coord p] i) := by
    fin_cases i
    · change SignType.sign (eval (A.line 0) p) = SignType.sign a * SignType.sign (coord p)
      rw [← sign_mul, ← first]
    · change SignType.sign (eval (A.line 1) p) = SignType.sign b * SignType.sign (1 - coord p)
      rw [← sign_mul, ← second]
  refine ⟨e, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sign_ne_zero.mpr hv₀
    · exact sign_ne_zero.mpr hu₁
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨coord p, funext fun i => (side p i).symm⟩
    · rintro ⟨t, rfl⟩
      let p := shift u u v t
      have ht : coord p = t := by simp [coord, p, a, eval_shift, hu₀, hv₀]
      exact ⟨p, funext fun i => by simpa only [ht] using side p i⟩

private theorem reorient (a b s : SignType) (ha : a ≠ 0) :
    (b * a) * (a * s) = b * s := by
  cases a <;> cases b <;> cases s <;> first | rfl | exact (ha rfl).elim

private theorem equivalent_of_same_case (A B : Arrangement 2) (h : Meets A ↔ Meets B) :
    Equivalent A B := by
  by_cases hA : Meets A
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    simp [AffineLinePair.covectors_of_intersect A hA,
      AffineLinePair.covectors_of_intersect B (h.mp hA)]
  · obtain ⟨a, ha, eA⟩ := covectors_of_parallel A hA
    obtain ⟨b, hb, eB⟩ := covectors_of_parallel B (fun hB => hA (h.mpr hB))
    refine ⟨Equiv.refl _, fun i => b i * a i, fun i => mul_ne_zero (hb i) (ha i), ?_⟩
    rw [eA, eB, ← Set.range_comp']
    congr 1
    funext t i
    exact (reorient (a i) (b i) (SignType.sign (![t, 1 - t] i)) (ha i)).symm

public theorem upper : UpperBound 2 2 := by
  classical
  intro A _
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => decide (Meets (A i))) (by decide)
  exact ⟨i, j, hij, equivalent_of_same_case _ _ (by simpa using heq)⟩

end LeapsInBounds.Proofs.AffineLineParallel
