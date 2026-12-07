module

public import LeapsInBounds.Statements.EquiangularLines
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gerzon's absolute bound for real equiangular lines

The rank-one symmetric matrices associated with unit representatives are
linearly independent. We store a symmetric matrix as a function on unordered
pairs of coordinates, including the diagonal, so the dimension is
`(d + 1).choose 2`. See Brouwer and Haemers, *Spectra of Graphs*,
Theorem 10.6.1. In dimension two this certifies the upper bound three.
-/

namespace LeapsInBounds.Proofs.EquiangularGerzon

open Finset RealInnerProductSpace
open scoped Sym2

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Sym (d : ℕ) := Sym2 (Fin d) → ℝ

private def outer {d : ℕ} (x : V d) : Sym d :=
  Sym2.lift ⟨fun i j => x i * x j, fun i j => mul_comm (x i) (x j)⟩

private noncomputable def trace (d : ℕ) : Sym d →ₗ[ℝ] ℝ :=
  ∑ k : Fin d, LinearMap.proj s(k,k)

private noncomputable def evaluate {d : ℕ} (y : V d) : Sym d →ₗ[ℝ] ℝ :=
  ∑ k : Fin d, ∑ l : Fin d, (y k * y l) • LinearMap.proj s(k,l)

private lemma trace_outer {d : ℕ} (x : V d) (hx : ‖x‖ = 1) : trace d (outer x) = 1 := by
  have hn := EuclideanSpace.real_norm_sq_eq x
  rw [hx] at hn
  simpa [trace, outer, LinearMap.sum_apply, pow_two] using hn.symm

private lemma evaluate_outer {d : ℕ} (y x : V d) :
    evaluate y (outer x) = ⟪x, y⟫ ^ 2 := by
  simp only [evaluate, outer, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    Sym2.lift_mk, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    star_trivial, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Gerzon's absolute bound in every real dimension. -/
public theorem absolute (d : ℕ) : EquiangularLines.UpperBound d ((d + 1).choose 2) := by
  classical
  intro m x hx
  obtain ⟨unit, a, ha, angle⟩ := hx
  let b := max a 0
  have hb : b < 1 := max_lt ha zero_lt_one
  have bpos : 0 ≤ b := le_max_right _ _
  have gram (i j : Fin m) : ⟪x i, x j⟫ ^ 2 = if i = j then 1 else b ^ 2 := by
    split_ifs with h
    · subst j
      simp [unit]
    · have hangle := angle i j h
      have ha₀ : 0 ≤ a := hangle ▸ abs_nonneg _
      rw [← sq_abs, hangle]
      simp [b, max_eq_left ha₀]
  have independent : LinearIndependent ℝ (fun i => outer (x i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have tr := congrArg (trace d) hc
    have sum_zero : ∑ i, c i = 0 := by
      simpa only [map_sum, map_smul, map_zero, trace_outer _ (unit _), smul_eq_mul, mul_one] using tr
    have ev := congrArg (evaluate (x j)) hc
    have ev_zero : ∑ i, c i * (if i = j then 1 else b ^ 2) = 0 := by
      simpa only [map_sum, map_smul, map_zero, evaluate_outer, gram, smul_eq_mul] using ev
    have split (i : Fin m) : c i * (if i = j then 1 else b ^ 2) =
        c i * b ^ 2 + (if i = j then c j * (1 - b ^ 2) else 0) := by
      by_cases h : i = j <;> simp [h]
      ring
    simp_rw [split] at ev_zero
    rw [sum_add_distrib, ← sum_mul, sum_zero, zero_mul, zero_add] at ev_zero
    have product : c j * (1 - b ^ 2) = 0 := by simpa using ev_zero
    have positive : 0 < 1 - b ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hb) (show 0 < 1 + b by linarith)]
    exact (mul_eq_zero.mp product).resolve_right positive.ne'
  have h := independent.fintype_card_le_finrank
  simpa only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Sym2.card] using h

/-- In the Euclidean plane at most three lines can have a common pairwise angle. -/
public theorem upper : EquiangularLines.UpperBound 2 3 := absolute 2

end LeapsInBounds.Proofs.EquiangularGerzon
