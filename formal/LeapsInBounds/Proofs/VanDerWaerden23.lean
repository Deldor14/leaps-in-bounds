module

public import LeapsInBounds.Statements.VanDerWaerden
import Mathlib.Tactic.IntervalCases

/-!
# A certificate for the upper bound W(2, 3) ≤ 9

This is a replay of `cert23` from [xor2k's Left to Solve proof, line 406](https://github.com/lefttosolve2/open-math-agents/blob/5aab6e2bb08741992b0277a9a0d2f13de2f633b8/proofs/wp-values-of-the-van-der-waerden-numbers.lean#L406) (Apache-2.0).
A left branch means that the queried position has the color of position four.
A right branch means it has the other color. Each leaf gives the start and
positive common difference of a monochromatic triple in positions zero to eight.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.VanDerWaerden23

open VanDerWaerden

/-- Every two-coloring of nine consecutive positions contains a monochromatic
three-term arithmetic progression. -/
theorem upper : UpperBound 2 3 9 := by
  intro c
  have ap (a b e : ℕ) (h : a < b ∧ e < 9 ∧ a + 2 * (b - a) = e)
      (hm : c b = c a) (he : c e = c a) : HasMonoAP 2 3 9 c := by
    have hb : a + (b - a) = b := by omega
    refine ⟨a, b - a, by omega, by omega, ?_⟩
    intro i hi
    interval_cases i <;> simp_all
  by_cases h2 : c 2 = c 4
  · by_cases h0 : c 0 = c 4
    · exact ap 0 2 4 (by decide) (by omega) (by omega)
    · by_cases h3 : c 3 = c 4
      · exact ap 2 3 4 (by decide) (by omega) (by omega)
      · by_cases h6 : c 6 = c 4
        · exact ap 2 4 6 (by decide) (by omega) (by omega)
        · exact ap 0 3 6 (by decide) (by omega) (by omega)
  · by_cases h5 : c 5 = c 4
    · by_cases h3 : c 3 = c 4
      · exact ap 3 4 5 (by decide) (by omega) (by omega)
      · by_cases h1 : c 1 = c 4
        · by_cases h6 : c 6 = c 4
          · exact ap 4 5 6 (by decide) (by omega) (by omega)
          · by_cases h0 : c 0 = c 4
            · by_cases h7 : c 7 = c 4
              · exact ap 1 4 7 (by decide) (by omega) (by omega)
              · by_cases h8 : c 8 = c 4
                · exact ap 0 4 8 (by decide) (by omega) (by omega)
                · exact ap 6 7 8 (by decide) (by omega) (by omega)
            · exact ap 0 3 6 (by decide) (by omega) (by omega)
        · exact ap 1 2 3 (by decide) (by omega) (by omega)
    · by_cases h8 : c 8 = c 4
      · by_cases h0 : c 0 = c 4
        · exact ap 0 4 8 (by decide) (by omega) (by omega)
        · by_cases h1 : c 1 = c 4
          · by_cases h6 : c 6 = c 4
            · exact ap 4 6 8 (by decide) (by omega) (by omega)
            · by_cases h3 : c 3 = c 4
              · by_cases h7 : c 7 = c 4
                · exact ap 1 4 7 (by decide) (by omega) (by omega)
                · exact ap 5 6 7 (by decide) (by omega) (by omega)
              · exact ap 0 3 6 (by decide) (by omega) (by omega)
          · exact ap 0 1 2 (by decide) (by omega) (by omega)
      · exact ap 2 5 8 (by decide) (by omega) (by omega)

end LeapsInBounds.Proofs.VanDerWaerden23
