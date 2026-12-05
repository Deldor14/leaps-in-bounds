module

public import LeapsInBounds.Statements.KissingNumber
import Mathlib.Algebra.BigOperators.Fin

namespace LeapsInBounds.Proofs.KissingLine

/-- On the real line a unit vector has coordinate either 1 or -1.
Separation permits at most one vector with each coordinate. -/
public theorem upper : KissingNumber.UpperBound 1 2 := by
  classical
  intro m x hx
  have coord (i : Fin m) : x i 0 = 1 ∨ x i 0 = -1 := by
    apply sq_eq_one_iff.mp
    simpa only [hx.1 i, one_pow, Fin.sum_univ_one] using
      (EuclideanSpace.real_norm_sq_eq (x i)).symm
  let sign : Fin m → Bool := fun i => decide (x i 0 = 1)
  have injective : Function.Injective sign := by
    intro i j h
    have hs : x i 0 = 1 ↔ x j 0 = 1 := by simpa [sign] using h
    have same : x i = x j := by
      ext k
      obtain rfl : k = (0 : Fin 1) := Subsingleton.elim _ _
      by_cases hi : x i 0 = 1
      · exact hi.trans (hs.mp hi).symm
      · exact ((coord i).resolve_left hi).trans ((coord j).resolve_left (hi ∘ hs.mpr)).symm
    by_contra hne
    have sep := hx.2 i j hne
    rw [same, dist_self] at sep
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) sep
  simpa using Fintype.card_le_of_injective sign injective

end LeapsInBounds.Proofs.KissingLine
