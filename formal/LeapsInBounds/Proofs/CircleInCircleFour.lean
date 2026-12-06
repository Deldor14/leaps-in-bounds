module

public import LeapsInBounds.Proofs.CircleInCircleBasic
import Mathlib.Tactic

/-!
# Four unit disks in a circle

The sharp value `1 + √2` is classical (M. G. Greening's solution to E1921,
American Mathematical Monthly 75 (1968), 192–193). The argument below uses
the fact that four vectors in the plane cannot have all pairwise angles obtuse.
-/

namespace LeapsInBounds.Proofs.CircleInCircleFour

open CircleInCircle CircleInCircleBasic

private theorem same_sign_pair (a b c : ℝ) :
    0 ≤ a*b ∨ 0 ≤ a*c ∨ 0 ≤ b*c := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    rcases le_total 0 c with hc | hc <;>
    first
    | exact Or.inl (mul_nonneg ha hb)
    | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos ha hb)
    | exact Or.inr (Or.inl (mul_nonneg ha hc))
    | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos ha hc))
    | exact Or.inr (Or.inr (mul_nonneg hb hc))
    | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hb hc))

/-- Among four planar vectors, two at distinct indices have nonnegative dot product. -/
public theorem exists_nonneg_dot (v : Fin 4 → Plane) :
    ∃ i j, i ≠ j ∧ 0 ≤ v i 0 * v j 0 + v i 1 * v j 1 := by
  by_contra! neg
  let det (i : Fin 4) := v 0 0 * v i 1 - v 0 1 * v i 0
  have contra (i j : Fin 4) (hi : 0 ≠ i) (hj : 0 ≠ j) (hij : i ≠ j)
      (hs : 0 ≤ det i * det j) : False := by
    have hp := mul_pos_of_neg_of_neg (neg 0 i hi) (neg 0 j hj)
    have hq := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ v 0 0 ^ 2 + v 0 1 ^ 2 by positivity) (neg i j hij).le
    dsimp [det] at hs
    linarith only [show (v 0 0 ^ 2 + v 0 1 ^ 2) * (v i 0 * v j 0 + v i 1 * v j 1) =
      (v 0 0*v i 0 + v 0 1*v i 1) * (v 0 0*v j 0 + v 0 1*v j 1) +
      (v 0 0*v i 1 - v 0 1*v i 0) * (v 0 0*v j 1 - v 0 1*v j 0) by ring, hp, hq, hs]
  rcases same_sign_pair (det 1) (det 2) (det 3) with h | h | h
  · exact contra 1 2 (by decide) (by decide) (by decide) h
  · exact contra 1 3 (by decide) (by decide) (by decide) h
  · exact contra 2 3 (by decide) (by decide) (by decide) h

/-- Four unit disks with disjoint interiors require an enclosing radius of at least `1 + √2`. -/
public theorem lower_four : RadicalLowerBound 4 [(1, 1), (1, 2)] 1 := by
  intro R c hc
  obtain ⟨i, j, hij, hdot⟩ := exists_nonneg_dot c
  obtain ⟨hR, hi⟩ := center_norm_sq (hc.2.1 i)
  have hj := (center_norm_sq (hc.2.1 j)).2
  have hd := four_le_dist_sq hc hij
  have hsq : 2 ≤ (R - 1)^2 := by nlinarith only [hi, hj, hd, hdot]
  have hroot := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ord : √2 ≤ R - 1 := by
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp (by linarith)
  simpa [radical, add_comm] using (show √2 + 1 ≤ R by linarith)

end LeapsInBounds.Proofs.CircleInCircleFour
