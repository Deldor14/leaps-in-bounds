module

public import LeapsInBounds.Proofs.CircleInCircleBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Closest directions and six unit disks

Graham's solution to E1921 (American Mathematical Monthly 75 (1968), 192–193)
uses the smallest angular gap between consecutive centers. We include the wrap
from the last direction to the first, so repeated directions and zero centers
require no special geometric assumptions.
-/

namespace LeapsInBounds.Proofs.CircleInCircleSix

open Real CircleInCircle CircleInCircleBasic

/-- Among at least two directions represented in a full turn, two have circular
separation at most the average gap. The cosine formulation is independent of
the choice of representatives at the endpoints. -/
public theorem close_directions {k : ℕ} (a : Fin (k+2) → ℝ)
    (lo : ∀ i, -π ≤ a i) (hi : ∀ i, a i ≤ π) :
    ∃ i j, i ≠ j ∧ cos (2 * π / ((k : ℝ) + 2)) ≤ cos (a i - a j) := by
  let δ := 2 * π / ((k : ℝ) + 2)
  have hk : 0 < (k : ℝ) + 2 := by positivity
  have full : ((k : ℝ) + 2)*δ = 2*π := by dsimp [δ]; field_simp
  have hδ : δ ≤ π := by
    apply (div_le_iff₀ hk).mpr
    nlinarith only [mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) k)]
  let p := Tuple.sort a
  let s := a ∘ p
  have mono : Monotone s := Tuple.monotone_sort a
  by_contra! separated
  have step (i : Fin (k + 1)) : δ < s i.succ - s i.castSucc := by
    by_contra! h
    have hc := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr (mono i.castSucc_le_succ)) hδ h
    exact (separated (p i.succ) (p i.castSucc) (p.injective.ne i.castSucc_lt_succ.ne')).not_ge hc
  have span (i : Fin (k+2)) : s 0 + (i.val : ℝ)*δ ≤ s i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := step i
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc] at *
      linarith
  let last : Fin (k+2) := Fin.last (k+1)
  have ne : (0 : Fin (k+2)) ≠ last := by
    intro e
    have := congrArg Fin.val e
    simp [last] at this
  have wrap : 0 ≤ s 0 - s last + 2*π := by
    linarith only [show -π ≤ s 0 from lo _, show s last ≤ π from hi _]
  have hs := span last
  rw [show (last.val : ℝ) = (k : ℝ) + 1 by simp [last]] at hs
  have gap : s 0 - s last + 2*π ≤ δ := by linarith only [hs, full]
  have hc := cos_le_cos_of_nonneg_of_le_pi wrap hδ gap
  rw [cos_add_two_pi] at hc
  exact (separated (p 0) (p last) (p.injective.ne ne)).not_ge hc

/-- Six packed unit disks require a container of radius at least three. -/
public theorem lower_six : RadicalLowerBound 6 [(3, 1)] 1 := by
  intro R c hc
  let z (i : Fin 6) : ℂ := ⟨c i 0, c i 1⟩
  let a (i : Fin 6) := (z i).arg
  obtain ⟨i,j,hij,hangle⟩ := close_directions (k := 4) a
    (fun t => (Complex.neg_pi_lt_arg _).le) (fun t => Complex.arg_le_pi _)
  have angle : 1/2 ≤ cos (a i - a j) := by
    convert hangle using 1
    norm_num
    rw [show 2*π/6 = π/3 by ring, cos_pi_div_three]
  have norms (t : Fin 6) : ‖z t‖^2 = c t 0 ^ 2 + c t 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]; ring
  have dot : ‖z i‖ * ‖z j‖ * cos (a i - a j) = c i 0*c j 0 + c i 1*c j 1 := by
    rw [cos_sub]
    calc
      _ = (‖z i‖*cos (a i))*(‖z j‖*cos (a j)) + (‖z i‖*sin (a i))*(‖z j‖*sin (a j)) := by ring
      _ = _ := by simp only [a, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]; rfl
  have strong := mul_nonneg (mul_nonneg (norm_nonneg (z i)) (norm_nonneg (z j)))
    (sub_nonneg.mpr angle)
  obtain ⟨hR,hi⟩ := center_norm_sq (hc.2.1 i)
  have hj := (center_norm_sq (hc.2.1 j)).2
  have hd := four_le_dist_sq hc hij
  have big : 4 ≤ (R-1)^2 := by
    rcases le_total ‖z i‖ ‖z j‖ with ord | ord
    · nlinarith only [hd, hj, norms i, dot, strong,
        mul_nonneg (norm_nonneg (z i)) (sub_nonneg.mpr ord)]
    · nlinarith only [hd, hi, norms j, dot, strong,
        mul_nonneg (norm_nonneg (z j)) (sub_nonneg.mpr ord)]
  have order : (2 : ℝ) ≤ R-1 :=
    (sq_le_sq₀ (by norm_num) (by linarith)).mp (by linarith)
  simpa [radical] using (show (3 : ℝ) ≤ R by linarith)

end LeapsInBounds.Proofs.CircleInCircleSix
