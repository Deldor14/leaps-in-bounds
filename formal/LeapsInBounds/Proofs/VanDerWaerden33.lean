module

public import LeapsInBounds.Statements.VanDerWaerden
import Mathlib.Tactic.IntervalCases

/-!
# The upper bound W(3, 3) ≤ 27

The three decision trees are adapted from
[xor2k's Left to Solve certificate](https://github.com/lefttosolve2/open-math-agents/blob/5aab6e2bb08741992b0277a9a0d2f13de2f633b8/proofs/wp-values-of-the-van-der-waerden-numbers.lean#L409) (Apache-2.0).
Each internal node inspects one position and has a branch for each color.
Each leaf records the start and positive common difference of a monochromatic
progression. We check the trees under three initial assignments around the
midpoint and prove that color permutations and reflection cover every case.
-/

namespace LeapsInBounds.Proofs.VanDerWaerden33

open VanDerWaerden

private inductive Tree where
  | ap (start step : ℕ)
  | split (pos : ℕ) (first second third : Tree)

/-- The three positions of the progression have already received this color. -/
private def covered (a d : ℕ) (xs : List ℕ) : Bool :=
  xs.contains a && xs.contains (a + d) && xs.contains (a + 2 * d)

private def Tree.check (xs ys zs : List ℕ) : Tree → Bool
  | .ap a d =>
    decide (0 < d ∧ a + 2 * d < 27) && (covered a d xs || covered a d ys || covered a d zs)
  | .split p l m r =>
    l.check (p :: xs) ys zs && m.check xs (p :: ys) zs && r.check xs ys (p :: zs)

private theorem thirdColor : ∀ a b : Fin 3, a ≠ b → ∃ e : Fin 3, a ≠ e ∧ b ≠ e := by decide

private theorem colorsExhaust : ∀ a b e x : Fin 3, a ≠ b → a ≠ e → b ≠ e →
    x = a ∨ x = b ∨ x = e := by decide

private theorem sound (c : ℕ → Fin 3) (a b e : Fin 3)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (tree : Tree) (xs ys zs : List ℕ)
    (hx : ∀ j ∈ xs, c j = a) (hy : ∀ j ∈ ys, c j = b) (hz : ∀ j ∈ zs, c j = e)
    (ok : tree.check xs ys zs = true) : HasMonoAP 3 3 27 c := by
  induction tree generalizing xs ys zs with
  | ap start d =>
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at ok
    obtain ⟨⟨hd, hn⟩, h⟩ := ok
    have finish (s : List ℕ) (color : Fin 3) (hits : covered start d s = true)
        (uniform : ∀ j ∈ s, c j = color) : HasMonoAP 3 3 27 c := by
      simp only [covered, Bool.and_eq_true, List.contains_iff_mem] at hits
      obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hits
      refine ⟨start, d, hd, hn, ?_⟩
      intro i hi
      interval_cases i
      · simp
      · simpa only [one_mul] using (uniform _ h₁).trans (uniform _ h₀).symm
      · exact (uniform _ h₂).trans (uniform _ h₀).symm
    rcases h with (h | h) | h
    · exact finish xs a h hx
    · exact finish ys b h hy
    · exact finish zs e h hz
  | split p l m r ihl ihm ihr =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    rcases colorsExhaust a b e (c p) hab hae hbe with h | h | h
    · apply ihl (p :: xs) ys zs _ hy hz ok.1.1
      simpa [h] using hx
    · apply ihm xs (p :: ys) zs hx _ hz ok.1.2
      simpa [h] using hy
    · apply ihr xs ys (p :: zs) hx hy _ ok.2
      simpa [h] using hz

/- The following named subtrees reproduce the numerical certificates of xor2k. -/


private def cSub20 : Tree :=
  (.split 21 (.ap 13 4) (.split 7 (.ap 7 5) (.ap 7 7) (.split 16 (.ap 8 4) (.ap 11 5) (.split 22
  (.ap 12 5) (.split 20 (.split 6 (.ap 6 7) (.ap 6 8) (.split 23 (.ap 17 3) (.ap 21 1) (.split 9
  (.ap 9 4) (.split 4 (.ap 4 8) (.ap 4 5) (.split 1 (.split 10 (.ap 8 2) (.ap 9 1) (.ap 4 6))
  (.ap 1 10) (.ap 1 3))) (.ap 9 7)))) (.ap 20 1) (.ap 16 2)) (.split 10 (.ap 8 2) (.split 9 (.ap
  9 4) (.ap 9 1) (.split 26 (.ap 8 9) (.split 2 (.split 5 (.ap 2 3) (.split 0 (.split 1 (.ap 0
  1) (.ap 1 10) (.split 4 (.ap 4 4) (.split 3 (.ap 3 5) (.ap 3 1) (.split 6 (.ap 0 6) (.ap 6 4)
  (.ap 3 3))) (.ap 1 3))) (.ap 0 5) (.ap 0 9)) (.ap 5 2)) (.ap 2 12) (.ap 2 7)) (.ap 18 4)))
  (.ap 10 6))))) (.split 15 (.ap 13 2) (.split 7 (.ap 7 5) (.ap 7 4) (.split 16 (.ap 8 4) (.ap
  14 1) (.split 26 (.ap 8 9) (.split 4 (.ap 4 4) (.ap 4 11) (.split 10 (.ap 8 2) (.split 9 (.ap
  9 4) (.ap 9 1) (.split 2 (.split 5 (.ap 2 3) (.ap 5 5) (.ap 5 2)) (.ap 2 12) (.ap 2 7))) (.ap
  4 6))) (.ap 16 5)))) (.ap 15 3)))

private def cSub21 : Tree :=
  (.split 16 (.ap 8 4) (.split 3 (.ap 3 5) (.split 19 (.split 7 (.ap 7 6) (.ap 3 4) (.split 25
  (.ap 13 6) (.ap 3 11) (.split 21 (.split 26 (.ap 12 7) (.split 20 (.ap 19 1) (.ap 14 6)
  (.split 15 (.split 9 (.ap 9 6) (.split 4 (.ap 4 4) (.ap 4 5) (.split 1 (.ap 1 7) (.split 5
  (.ap 5 8) (.ap 1 4) (.split 6 (.split 10 (.ap 8 2) (.ap 9 1) (.ap 4 3)) (.ap 6 10) (.ap 5 1)))
  (.ap 1 3))) (.ap 9 8)) (.ap 14 1) (.ap 15 5))) (.split 10 (.ap 8 2) (.split 4 (.ap 4 4) (.ap 4
  6) (.split 9 (.split 6 (.ap 6 3) (.ap 6 5) (.split 5 (.ap 5 8) (.split 1 (.split 15 (.ap 1 7)
  (.ap 5 5) (.ap 4 11)) (.ap 1 2) (.ap 1 3)) (.ap 5 1))) (.ap 9 1) (.ap 9 8))) (.ap 10 8))) (.ap
  11 5) (.ap 17 4)))) (.ap 3 8) (.ap 17 1)) (.split 10 (.ap 8 2) (.split 4 (.ap 4 4) (.ap 4 6)
  (.split 6 (.split 9 (.ap 6 3) (.ap 9 1) (.split 0 (.ap 0 6) (.split 5 (.split 2 (.ap 2 3)
  (.split 1 (.split 7 (.ap 1 6) (.ap 0 7) (.split 15 (.ap 1 7) (.ap 14 1) (.ap 3 6))) (.ap 0 1)
  (.ap 1 8)) (.ap 2 1)) (.ap 0 5) (.ap 3 1)) (.ap 0 9))) (.ap 6 5) (.split 9 (.split 5 (.ap 5 4)
  (.split 0 (.split 15 (.ap 9 3) (.ap 5 5) (.split 21 (.split 24 (.ap 0 12) (.split 19 (.split
  20 (.ap 19 1) (.ap 16 4) (.split 22 (.split 2 (.ap 2 10) (.split 23 (.ap 19 2) (.ap 5 9) (.ap
  17 3)) (.ap 2 2)) (.ap 10 6) (.ap 18 2))) (.ap 14 5) (.ap 15 2)) (.ap 6 9)) (.ap 11 5) (.ap 15
  3))) (.ap 0 5) (.ap 0 3)) (.ap 4 1)) (.ap 9 1) (.ap 3 3)))) (.ap 3 7))) (.ap 16 1))

private def cSub22 : Tree :=
  (.split 17 cSub20 (.ap 11 3) cSub21)

private def cSub23 : Tree :=
  (.split 18 (.ap 8 5) (.split 4 (.ap 4 4) (.ap 4 7) (.split 10 (.ap 8 2) (.ap 10 4) (.split 16
  (.ap 8 4) (.ap 14 2) (.ap 4 6)))) cSub22)

private def cSub24 : Tree :=
  (.split 7 (.ap 7 5) (.split 9 (.ap 9 4) (.ap 7 2) (.split 15 (.ap 13 2) (.ap 7 4) (.split 3
  (.split 10 (.ap 3 7) (.split 21 (.ap 3 9) (.ap 7 7) (.ap 9 6)) (.ap 8 1)) (.ap 3 4) (.ap 3
  6)))) (.split 9 (.ap 9 4) (.split 22 (.ap 12 5) (.split 6 (.split 0 (.ap 0 6) (.ap 0 11)
  (.split 4 (.split 18 (.ap 6 6) (.ap 14 4) (.split 10 (.split 16 (.ap 4 6) (.split 2 (.ap 2 4)
  (.ap 2 7) (.split 5 (.ap 4 1) (.split 1 (.split 15 (.ap 13 2) (.ap 14 1) (.split 19 (.ap 1 9)
  (.ap 9 5) (.split 20 (.ap 4 8) (.split 21 (.ap 13 4) (.ap 11 5) (.ap 15 3)) (.ap 18 1)))) (.ap
  1 4) (.ap 0 1)) (.ap 2 3))) (.ap 0 8)) (.ap 9 1) (.split 2 (.ap 2 2) (.split 5 (.ap 4 1)
  (.split 16 (.split 19 (.ap 13 3) (.ap 9 5) (.split 1 (.split 20 (.ap 4 8) (.ap 2 9) (.ap 0
  10)) (.ap 1 4) (.ap 1 9))) (.ap 2 7) (.ap 0 8)) (.ap 0 5)) (.ap 2 8)))) (.ap 4 5) (.ap 0 4)))
  (.ap 6 8) (.ap 6 1)) (.split 15 (.ap 13 2) (.split 21 (.ap 13 4) (.ap 9 6) (.split 16 (.split
  10 (.ap 10 3) (.ap 9 1) (.split 4 (.split 19 (.ap 13 3) (.ap 9 5) (.split 20 (.ap 4 8) (.split
  25 (.split 1 (.ap 1 12) (.split 6 (.split 2 (.ap 2 2) (.ap 2 9) (.split 5 (.ap 4 1) (.ap 1 4)
  (.ap 2 3))) (.ap 1 5) (.ap 6 2)) (.ap 1 9)) (.ap 15 5) (.ap 19 3)) (.ap 20 1))) (.ap 4 5) (.ap
  4 3))) (.ap 14 1) (.split 10 (.split 3 (.ap 3 7) (.ap 3 6) (.split 19 (.split 5 (.ap 5 7)
  (.split 1 (.ap 1 9) (.ap 1 4) (.split 4 (.split 20 (.ap 4 8) (.split 2 (.split 0 (.ap 0 2)
  (.split 6 (.ap 2 4) (.split 18 (.ap 2 8) (.ap 0 9) (.split 23 (.split 24 (.ap 2 11) (.ap 6 9)
  (.ap 8 8)) (.ap 5 9) (.ap 21 1))) (.ap 6 1)) (.ap 0 8)) (.ap 2 9) (.ap 1 1)) (.ap 20 1)) (.ap
  4 5) (.ap 1 3))) (.ap 3 2)) (.ap 9 5) (.ap 16 3))) (.ap 9 1) (.ap 10 6)))) (.ap 8 7))) (.ap 7
  1)))

private def cSub25 : Tree :=
  (.split 9 (.split 15 (.ap 9 3) (.ap 11 4) (.split 24 (.split 22 (.ap 22 2) (.split 0 (.ap 0
  13) (.ap 0 11) (.split 6 (.ap 6 3) (.ap 6 8) (.split 3 (.split 16 (.split 10 (.ap 10 3)
  (.split 1 (.split 7 (.ap 1 6) (.split 4 (.split 18 (.ap 12 6) (.ap 14 4) (.split 21 (.ap 3 9)
  (.ap 7 7) (.ap 15 3))) (.ap 4 3) (.ap 0 4)) (.ap 6 1)) (.ap 1 9) (.ap 1 7)) (.ap 6 2)) (.ap 16
  3) (.ap 0 8)) (.ap 3 8) (.ap 0 3)))) (.ap 8 7)) (.ap 14 5) (.split 6 (.ap 6 3) (.split 1
  (.split 10 (.split 16 (.ap 10 3) (.ap 6 5) (.ap 8 8)) (.ap 6 4) (.ap 10 7)) (.ap 1 5) (.ap 1
  7)) (.ap 6 9)))) (.ap 9 5) (.split 10 (.split 7 (.ap 7 3) (.split 0 (.ap 0 13) (.ap 0 7)
  (.split 16 (.ap 10 3) (.split 18 (.ap 10 8) (.ap 14 2) (.ap 0 9)) (.ap 0 8))) (.ap 7 1))
  (.split 1 (.split 7 (.ap 1 6) (.split 0 (.ap 0 13) (.ap 0 7) (.split 4 (.split 15 (.ap 4 11)
  (.ap 11 4) (.split 3 (.split 18 (.split 6 (.ap 6 6) (.ap 6 4) (.split 21 (.ap 3 9) (.ap 7 7)
  (.ap 9 6))) (.ap 10 4) (.ap 0 9)) (.ap 3 8) (.ap 3 6))) (.ap 4 3) (.ap 0 4))) (.ap 7 1)) (.ap
  1 9) (.ap 1 8)) (.ap 8 1)))

private def cSub26 : Tree :=
  (.split 18 (.split 15 (.ap 12 3) (.split 24 (.ap 12 6) (.split 6 (.ap 6 6) (.ap 6 9) (.split 4
  (.split 7 (.split 10 (.ap 10 8) (.split 20 (.ap 4 8) (.ap 10 5) (.split 23 (.ap 13 5) (.split
  22 (.ap 4 9) (.ap 22 1) (.split 16 (.split 21 (.ap 16 5) (.split 1 (.ap 1 6) (.ap 1 10)
  (.split 9 (.split 5 (.ap 5 4) (.ap 5 9) (.split 2 (.ap 2 7) (.split 25 (.ap 7 9) (.ap 21 2)
  (.ap 19 3)) (.ap 2 3))) (.ap 9 6) (.ap 1 8))) (.ap 17 2)) (.ap 14 1) (.ap 16 3))) (.ap 17 3)))
  (.ap 6 2)) (.ap 7 4) (.ap 6 1)) (.ap 4 10) (.ap 4 2))) (.split 10 (.ap 10 8) (.split 6 (.ap 6
  6) (.ap 6 4) (.split 7 (.split 16 (.split 20 (.ap 12 4) (.ap 10 5) (.split 21 (.ap 16 5)
  (.split 1 (.ap 1 6) (.ap 1 10) (.split 9 (.split 5 (.ap 5 4) (.ap 5 5) (.split 2 (.ap 2 7)
  (.split 22 (.ap 18 4) (.split 0 (.ap 0 13) (.ap 0 11) (.split 23 (.ap 9 7) (.ap 21 1) (.ap 17
  3))) (.ap 20 2)) (.ap 2 3))) (.ap 9 6) (.ap 1 8))) (.ap 17 2))) (.ap 14 1) (.ap 8 8)) (.ap 7
  4) (.ap 6 1))) (.ap 10 7))) (.ap 15 2)) (.split 15 (.split 4 (.ap 4 11) (.ap 4 7) (.split 0
  (.ap 0 13) (.split 9 (.ap 9 3) (.ap 0 9) (.split 7 (.split 1 (.ap 1 6) (.split 2 (.ap 2 5)
  (.ap 0 1) (.split 6 (.split 5 (.ap 5 1) (.split 3 (.split 10 (.ap 7 3) (.ap 0 5) (.ap 8 1))
  (.ap 1 2) (.ap 2 1)) (.ap 2 3)) (.ap 1 5) (.ap 4 2))) (.ap 1 8)) (.ap 0 7) (.ap 7 1))) (.ap 0
  4))) (.split 21 (.split 16 (.ap 16 5) (.ap 14 2) (.split 0 (.ap 0 13) (.split 22 (.split 4
  (.ap 4 9) (.ap 4 7) (.split 10 (.split 7 (.ap 7 3) (.ap 0 7) (.split 9 (.split 6 (.ap 6 3)
  (.split 1 (.split 3 (.ap 3 9) (.ap 0 3) (.split 2 (.ap 2 10) (.split 5 (.ap 5 8) (.split 20
  (.ap 20 1) (.ap 2 9) (.split 23 (.ap 1 11) (.ap 5 9) (.ap 17 3))) (.ap 3 2)) (.ap 2 1))) (.ap
  1 5) (.ap 1 3)) (.ap 4 2)) (.ap 0 9) (.ap 7 1))) (.ap 10 4) (.ap 4 6))) (.ap 0 11) (.ap 16 3))
  (.ap 0 8))) (.ap 15 3) (.ap 17 2)) (.ap 15 2)) (.ap 17 1))

private def cSub27 : Tree :=
  (.split 19 (.ap 12 7) cSub25 cSub26)

private def cSub28 : Tree :=
  (.split 24 (.ap 2 11) (.split 22 (.ap 2 10) (.ap 22 2) (.split 19 (.split 25 (.ap 13 6) (.ap
  24 1) (.split 16 (.ap 13 3) (.split 15 (.split 9 (.ap 9 3) (.split 7 (.ap 7 6) (.ap 7 2)
  (.split 6 (.split 4 (.ap 2 2) (.ap 4 10) (.split 0 (.ap 0 6) (.split 10 (.ap 2 4) (.ap 9 1)
  (.ap 4 3)) (.ap 0 4))) (.ap 6 10) (.ap 6 1))) (.ap 9 8)) (.ap 14 1) (.ap 8 7)) (.split 7 (.ap
  7 6) (.split 0 (.split 4 (.ap 0 2) (.ap 4 10) (.split 6 (.ap 0 6) (.split 1 (.ap 0 1) (.ap 1
  5) (.split 5 (.ap 5 7) (.ap 5 1) (.split 3 (.split 9 (.split 10 (.split 15 (.ap 3 6) (.ap 6 9)
  (.ap 5 10)) (.ap 6 4) (.ap 10 6)) (.ap 7 2) (.ap 9 8)) (.ap 3 4) (.ap 1 2)))) (.ap 4 2))) (.ap
  0 7) (.ap 0 8)) (.ap 7 9)))) (.ap 14 5) (.split 25 (.split 18 (.split 15 (.ap 12 3) (.split 6
  (.ap 6 6) (.ap 6 9) (.split 4 (.split 7 (.ap 2 5) (.ap 7 4) (.ap 6 1)) (.ap 4 11) (.ap 4 2)))
  (.ap 8 7)) (.split 16 (.split 10 (.ap 10 3) (.ap 10 8) (.split 1 (.ap 1 12) (.split 6 (.split
  4 (.ap 2 2) (.ap 4 10) (.split 0 (.ap 0 6) (.split 7 (.ap 7 9) (.ap 0 7) (.ap 4 3)) (.ap 0
  4))) (.ap 1 5) (.ap 6 2)) (.ap 1 9))) (.ap 14 2) (.ap 16 3)) (.ap 17 1)) (.ap 24 1) (.ap 19
  3)))) (.split 20 (.split 16 (.ap 12 4) (.split 6 (.ap 6 7) (.ap 6 10) (.split 4 (.ap 4 8)
  (.split 7 (.ap 2 5) (.split 10 (.split 0 (.ap 0 10) (.ap 0 7) (.split 3 (.split 1 (.ap 1 1)
  (.ap 1 3) (.split 9 (.split 15 (.ap 3 6) (.ap 4 11) (.ap 6 9)) (.ap 4 5) (.ap 1 8))) (.ap 3 4)
  (.ap 0 3))) (.ap 4 6) (.ap 10 7)) (.ap 6 1)) (.ap 4 2))) (.ap 8 8)) (.ap 14 6) (.split 22 (.ap
  2 10) (.split 6 (.split 0 (.ap 0 6) (.ap 0 11) (.split 4 (.ap 2 2) (.split 9 (.ap 6 3) (.ap 4
  5) (.split 7 (.ap 2 5) (.split 1 (.split 3 (.ap 1 1) (.ap 3 4) (.split 10 (.ap 2 4) (.ap 4 3)
  (.ap 0 10))) (.ap 1 3) (.ap 1 8)) (.ap 7 1))) (.ap 0 4))) (.ap 6 8) (.split 7 (.ap 2 5)
  (.split 15 (.split 9 (.ap 9 3) (.ap 7 2) (.split 3 (.split 1 (.ap 1 1) (.split 4 (.ap 2 1)
  (.ap 1 3) (.ap 4 2)) (.ap 1 8)) (.ap 3 4) (.ap 3 3))) (.ap 7 4) (.ap 6 9)) (.ap 6 1))) (.ap 20
  2))))

private def cSub29 : Tree :=
  (.split 19 (.ap 5 7) (.split 9 (.ap 5 4) (.ap 9 5) (.split 21 (.ap 5 8) (.split 1 (.split 3
  (.ap 1 2) (.ap 3 8) (.split 7 (.ap 1 6) (.ap 7 7) (.ap 7 1))) (.ap 1 10) (.ap 1 8)) (.split 15
  (.split 10 (.ap 5 5) (.split 1 (.split 3 (.ap 1 2) (.ap 3 8) (.split 6 (.split 4 (.ap 4 1)
  (.split 7 (.ap 1 6) (.ap 4 3) (.ap 7 1)) (.ap 2 1)) (.ap 6 4) (.ap 3 3))) (.ap 1 9) (.ap 1 8))
  (.ap 8 1)) (.ap 11 4) (.ap 9 6)))) (.split 21 (.ap 5 8) (.split 9 (.ap 5 4) (.split 15 (.split
  10 (.ap 5 5) (.ap 9 1) (.split 1 (.split 3 (.ap 1 2) (.split 6 (.split 4 (.ap 4 1) (.ap 4 5)
  (.split 0 (.ap 0 6) (.split 7 (.ap 1 6) (.ap 7 7) (.ap 4 3)) (.ap 0 4))) (.ap 3 3) (.ap 2 4))
  (.ap 3 7)) (.ap 1 10) (.ap 1 9))) (.ap 9 6) (.ap 15 2)) (.split 1 (.split 7 (.ap 1 6) (.ap 7
  7) (.ap 7 1)) (.ap 1 10) (.ap 1 8))) (.ap 17 2)))

private def cSub30 : Tree :=
  (.split 4 (.ap 4 8) (.split 6 (.ap 6 7) (.ap 4 1) (.split 15 (.split 9 (.ap 9 3) (.ap 4 5)
  (.split 3 (.split 10 (.ap 10 5) (.split 7 (.split 1 (.ap 1 6) (.split 16 (.ap 12 4) (.ap 4 6)
  (.ap 2 7)) (.ap 1 8)) (.ap 4 3) (.ap 7 1)) (.ap 2 4)) (.ap 3 1) (.ap 3 3))) (.ap 4 11) (.split
  16 (.ap 12 4) (.split 10 (.split 7 (.ap 7 3) (.split 0 (.ap 0 10) (.ap 0 7) (.split 1 (.split
  3 (.split 19 (.ap 1 9) (.split 21 (.ap 3 9) (.ap 7 7) (.split 9 (.split 18 (.split 22 (.ap 18
  2) (.ap 16 3) (.ap 8 7)) (.ap 4 7) (.ap 15 3)) (.ap 9 5) (.ap 9 6))) (.ap 15 2)) (.ap 3 4)
  (.ap 0 3)) (.ap 1 3) (.ap 1 7))) (.ap 6 1)) (.ap 4 6) (.ap 2 4)) (.ap 15 1)))) (.split 6 (.ap
  6 7) (.split 16 (.ap 12 4) (.ap 6 10) (.split 10 (.split 0 (.ap 0 10) (.split 3 (.split 7 (.ap
  7 3) (.ap 0 7) (.split 1 (.split 15 (.ap 10 5) (.split 19 (.ap 1 9) (.ap 11 4) (.split 21 (.ap
  3 9) (.split 9 (.split 18 (.split 22 (.ap 18 2) (.ap 0 11) (.ap 16 3)) (.ap 15 3) (.ap 17 1))
  (.ap 9 6) (.ap 2 7)) (.ap 17 2))) (.ap 15 1)) (.ap 1 5) (.ap 1 3))) (.ap 0 3) (.ap 2 1)) (.ap
  0 8)) (.ap 6 4) (.ap 4 6))) (.ap 4 2)))

private def cSub31 : Tree :=
  (.split 23 (.split 1 (.ap 1 11) (.split 3 (.ap 3 10) (.ap 1 2) (.split 6 (.split 9 (.ap 6 3)
  (.ap 1 4) (.split 18 (.ap 6 6) (.split 4 (.split 10 (.split 7 (.ap 7 3) (.split 0 (.ap 0 6)
  (.ap 0 7) (.split 15 (.split 16 (.ap 4 6) (.ap 14 2) (.ap 0 8)) (.ap 7 4) (.ap 3 6))) (.ap 7
  1)) (.ap 10 8) (.ap 3 7)) (.ap 4 7) (.ap 2 1)) (.split 0 (.ap 0 6) (.split 7 (.split 10 (.ap 7
  3) (.ap 0 5) (.ap 2 8)) (.ap 0 7) (.ap 7 1)) (.ap 0 9)))) (.ap 1 5) (.split 9 (.split 15 (.ap
  9 3) (.split 4 (.split 7 (.split 10 (.ap 7 3) (.ap 5 5) (.ap 3 7)) (.ap 7 4) (.ap 6 1)) (.ap 4
  11) (.ap 4 2)) (.split 16 (.ap 9 7) (.split 18 (.ap 13 5) (.ap 14 2) (.split 21 (.split 19
  (.ap 19 2) (.split 10 (.split 7 (.ap 7 3) (.split 0 (.split 4 (.split 22 (.ap 4 9) (.ap 16 3)
  (.ap 8 7)) (.ap 1 3) (.ap 4 2)) (.ap 0 7) (.ap 0 3)) (.ap 6 1)) (.ap 1 9) (.ap 2 8)) (.ap 15
  2)) (.ap 1 10) (.ap 15 3))) (.ap 15 1))) (.ap 1 4) (.ap 3 3)))) (.split 3 (.ap 3 10) (.split
  19 (.split 7 (.ap 7 6) (.ap 3 4) (.split 4 (.split 15 (.ap 15 4) (.split 9 (.split 6 (.ap 6 3)
  (.split 0 (.split 16 (.ap 9 7) (.ap 6 10) (.split 18 (.ap 0 9) (.split 21 (.ap 19 2) (.ap 15
  3) (.split 22 (.ap 4 9) (.ap 6 8) (.ap 20 1))) (.ap 16 2))) (.ap 0 3) (.ap 0 1)) (.ap 6 1))
  (.ap 3 6) (.ap 1 8)) (.ap 1 7)) (.ap 3 1) (.ap 1 3))) (.ap 3 8) (.split 18 (.ap 13 5) (.split
  10 (.split 7 (.ap 7 3) (.ap 3 4) (.split 4 (.split 16 (.ap 4 6) (.ap 14 2) (.split 22 (.ap 4
  9) (.ap 18 4) (.ap 16 3))) (.ap 4 7) (.ap 1 3))) (.ap 10 8) (.ap 1 9)) (.ap 18 1))) (.ap 1
  1))) (.ap 5 9) (.ap 17 3))

private def cSub32 : Tree :=
  (.split 20 cSub30 (.ap 14 6) cSub31)

private def cSub33 : Tree :=
  (.split 5 cSub29 cSub32 (.ap 2 3))

private def cSub34 : Tree :=
  (.split 2 cSub28 (.ap 2 12) cSub33)

private def cSub35 : Tree :=
  (.split 26 cSub27 cSub34 (.ap 8 9))

private def cSub36 : Tree :=
  (.split 17 cSub24 (.ap 11 3) cSub35)

private def cSub37 : Tree :=
  (.split 8 cSub23 (.ap 8 3) cSub36)

private def cSub38 : Tree :=
  (.split 10 (.ap 7 3) (.split 1 (.ap 1 6) (.ap 1 9) (.split 6 (.split 9 (.ap 6 3) (.ap 9 5)
  (.split 5 (.ap 5 1) (.split 0 (.ap 0 6) (.ap 0 5) (.split 2 (.ap 2 5) (.split 8 (.ap 6 1) (.ap
  2 6) (.split 15 (.split 17 (.ap 7 5) (.split 18 (.ap 6 6) (.ap 2 8) (.ap 0 9)) (.ap 1 8)) (.ap
  5 5) (.ap 1 7))) (.ap 0 1))) (.ap 1 4))) (.ap 6 4) (.ap 1 5))) (.split 9 (.split 17 (.ap 7 5)
  (.split 15 (.ap 9 3) (.ap 15 2) (.split 5 (.ap 5 4) (.split 20 (.split 18 (.split 23 (.ap 13
  5) (.ap 5 9) (.split 24 (.ap 12 6) (.ap 14 5) (.split 6 (.ap 6 7) (.split 4 (.ap 4 8) (.ap 4
  1) (.split 16 (.ap 12 4) (.split 22 (.ap 18 2) (.ap 6 8) (.ap 22 1)) (.ap 4 6))) (.ap 6 9))))
  (.ap 17 1) (.split 2 (.ap 2 5) (.split 4 (.ap 4 8) (.split 6 (.ap 6 7) (.ap 2 2) (.split 1
  (.ap 1 6) (.split 8 (.ap 7 1) (.ap 2 6) (.ap 6 2)) (.ap 1 5))) (.ap 4 7)) (.ap 2 8))) (.ap 14
  3) (.ap 10 5)) (.ap 5 5))) (.split 5 (.ap 5 4) (.split 23 (.split 3 (.ap 3 10) (.split 1 (.ap
  1 11) (.ap 1 2) (.split 6 (.ap 6 3) (.split 24 (.split 0 (.ap 0 12) (.ap 0 3) (.split 2 (.ap 2
  11) (.split 8 (.ap 7 1) (.ap 2 6) (.split 4 (.split 15 (.ap 7 8) (.split 16 (.ap 9 7) (.ap 14
  1) (.ap 0 8)) (.ap 1 7)) (.ap 2 2) (.ap 0 4))) (.ap 0 1))) (.ap 14 5) (.ap 10 7)) (.ap 1 5)))
  (.ap 3 7)) (.ap 5 9) (.ap 11 6)) (.ap 5 6))) (.ap 9 5) (.ap 9 1)))

private def cSub39 : Tree :=
  (.split 10 (.ap 7 3) (.split 18 (.split 6 (.ap 6 6) (.ap 6 4) (.split 1 (.ap 1 6) (.split 15
  (.ap 12 3) (.split 8 (.ap 8 5) (.ap 1 7) (.split 5 (.split 3 (.ap 3 2) (.split 2 (.ap 2 5)
  (.ap 1 1) (.split 9 (.ap 5 4) (.ap 3 6) (.split 16 (.split 17 (.ap 7 5) (.ap 3 7) (.split 20
  (.ap 12 4) (.ap 10 5) (.ap 2 9))) (.ap 14 1) (.ap 2 7)))) (.ap 3 8)) (.ap 5 5) (.ap 5 3)))
  (.ap 11 4)) (.ap 1 5))) (.ap 10 4) (.split 17 (.ap 7 5) (.split 3 (.split 20 (.split 4 (.ap 4
  8) (.split 6 (.ap 6 7) (.ap 6 4) (.split 1 (.ap 1 6) (.split 16 (.ap 12 4) (.ap 4 6) (.ap 6
  5)) (.ap 1 5))) (.ap 4 7)) (.ap 14 3) (.ap 18 1)) (.ap 3 7) (.ap 3 8)) (.ap 17 1))) (.split 1
  (.ap 1 6) (.split 9 (.split 15 (.ap 9 3) (.split 8 (.ap 7 1) (.ap 1 7) (.split 5 (.ap 5 4)
  (.split 3 (.split 6 (.ap 6 3) (.split 23 (.ap 3 10) (.ap 5 9) (.split 17 (.ap 7 5) (.split 21
  (.ap 3 9) (.split 18 (.split 24 (.ap 12 6) (.ap 6 9) (.split 16 (.split 20 (.ap 12 4) (.ap 14
  3) (.split 0 (.ap 0 9) (.split 2 (.ap 2 7) (.ap 0 1) (.ap 2 9)) (.ap 0 10))) (.ap 15 1) (.ap 8
  8))) (.ap 15 3) (.split 2 (.ap 2 5) (.split 4 (.split 20 (.ap 4 8) (.ap 14 3) (.ap 18 1)) (.ap
  2 2) (.ap 4 7)) (.ap 2 8))) (.ap 19 2)) (.ap 11 6))) (.ap 6 2)) (.ap 1 2) (.ap 3 8)) (.ap 5
  3))) (.ap 11 4)) (.split 17 (.ap 7 5) (.ap 1 8) (.split 5 (.split 3 (.ap 3 2) (.split 2 (.ap 2
  5) (.ap 1 1) (.split 6 (.ap 5 1) (.ap 3 3) (.ap 2 4))) (.ap 3 8)) (.ap 1 4) (.ap 5 6))) (.ap 9
  1)) (.ap 1 9)))

private def cSub40 : Tree :=
  (.split 19 (.ap 7 6) cSub38 cSub39)

private def cSub41 : Tree :=
  (.split 3 (.ap 3 9) (.ap 3 2) (.split 0 (.split 6 (.ap 0 6) (.ap 5 1) (.split 9 (.split 19
  (.split 16 (.ap 13 3) (.split 15 (.ap 9 6) (.ap 14 1) (.split 18 (.ap 0 9) (.ap 14 2) (.split
  23 (.ap 19 2) (.ap 5 9) (.split 17 (.ap 13 4) (.split 20 (.ap 19 1) (.ap 14 3) (.split 24 (.ap
  0 12) (.split 4 (.split 2 (.ap 0 2) (.split 8 (.ap 4 4) (.ap 8 8) (.split 10 (.split 1 (.ap 1
  9) (.split 22 (.ap 4 9) (.split 25 (.ap 13 6) (.ap 7 9) (.ap 11 7)) (.ap 8 7)) (.ap 1 7)) (.ap
  10 7) (.ap 10 5))) (.ap 2 9)) (.ap 4 10) (.ap 4 7)) (.ap 6 9))) (.ap 11 6))))) (.ap 6 5))
  (.split 24 (.ap 0 12) (.ap 14 5) (.split 15 (.ap 9 6) (.split 16 (.split 10 (.ap 10 3) (.ap 5
  5) (.split 2 (.ap 2 7) (.split 8 (.ap 0 8) (.ap 2 6) (.ap 6 2)) (.ap 2 4))) (.ap 14 1) (.ap 6
  5)) (.ap 6 9))) (.ap 3 8)) (.ap 5 2) (.ap 3 3))) (.ap 0 7) (.split 6 (.split 9 (.ap 6 3) (.ap
  5 2) (.split 18 (.ap 6 6) (.split 10 (.split 16 (.ap 10 3) (.ap 14 2) (.split 2 (.ap 2 4)
  (.split 8 (.ap 8 2) (.ap 2 6) (.ap 0 8)) (.ap 2 7))) (.ap 10 4) (.ap 9 1)) (.ap 0 9))) (.ap 5
  1) (.ap 0 3))))

private def cSub42 : Tree :=
  (.split 17 (.ap 13 4) (.split 8 (.split 4 (.ap 4 4) (.split 10 (.ap 8 2) (.ap 4 3) (.split 0
  (.split 9 (.split 15 (.ap 9 6) (.split 16 (.ap 0 8) (.ap 15 1) (.split 6 (.ap 0 6) (.split 22
  (.split 2 (.ap 2 10) (.ap 2 2) (.split 18 (.ap 0 9) (.split 20 (.ap 20 1) (.ap 14 3) (.ap 2
  9)) (.ap 2 8))) (.ap 6 8) (.ap 10 6)) (.ap 6 5))) (.ap 5 5)) (.ap 4 5) (.ap 9 1)) (.ap 0 7)
  (.ap 0 5))) (.split 3 (.ap 3 9) (.split 10 (.ap 8 2) (.ap 3 7) (.split 0 (.split 6 (.ap 0 6)
  (.split 9 (.split 15 (.ap 9 6) (.split 16 (.ap 0 8) (.ap 15 1) (.ap 4 6)) (.ap 5 5)) (.ap 3 3)
  (.ap 9 1)) (.ap 4 1)) (.ap 0 7) (.ap 0 5))) (.ap 3 1))) (.split 20 (.split 6 (.ap 6 7) (.ap 6
  1) (.split 4 (.ap 4 8) (.split 1 (.split 16 (.ap 12 4) (.split 25 (.ap 1 12) (.ap 7 9) (.split
  15 (.split 9 (.ap 9 6) (.ap 4 5) (.split 3 (.ap 3 9) (.split 10 (.ap 10 5) (.ap 3 7) (.ap 9
  1)) (.ap 3 3))) (.ap 15 1) (.ap 5 10))) (.ap 6 5)) (.ap 1 3) (.ap 1 5)) (.ap 4 1))) (.ap 8 6)
  (.split 2 (.split 0 (.split 6 (.ap 0 6) (.ap 6 1) (.split 1 (.ap 0 1) (.split 4 (.ap 0 2) (.ap
  1 3) (.ap 4 1)) (.ap 1 5))) (.ap 0 7) (.split 22 (.ap 2 10) (.split 10 (.split 6 (.ap 2 4)
  (.ap 6 8) (.split 3 (.ap 3 9) (.split 16 (.ap 10 3) (.split 18 (.ap 2 8) (.ap 14 4) (.split 9
  (.split 15 (.ap 9 6) (.ap 8 7) (.split 19 (.split 1 (.ap 1 9) (.split 4 (.split 24 (.ap 2 11)
  (.ap 8 8) (.ap 6 9)) (.ap 1 3) (.ap 4 7)) (.ap 1 5)) (.ap 16 3) (.ap 11 4))) (.ap 7 1) (.ap 0
  9))) (.ap 6 5)) (.ap 0 3))) (.split 3 (.ap 3 9) (.ap 3 7) (.split 4 (.split 6 (.ap 2 2) (.ap 6
  8) (.ap 0 3)) (.ap 4 3) (.ap 3 1))) (.ap 0 10)) (.ap 0 11))) (.ap 2 6) (.ap 2 9))) (.ap 5 3))
  (.ap 5 6))

private def cSub43 : Tree :=
  (.split 5 (.ap 5 8) cSub41 cSub42)

private def cSub44 : Tree :=
  (.split 8 (.ap 8 4) (.ap 8 6) (.split 26 (.split 0 (.ap 0 13) (.ap 0 7) (.split 6 (.ap 6 10)
  (.split 5 (.split 10 (.ap 10 3) (.ap 6 4) (.split 9 (.ap 5 4) (.split 4 (.split 3 (.ap 3 1)
  (.ap 3 3) (.split 17 (.split 19 (.ap 12 7) (.ap 9 5) (.ap 3 8)) (.ap 14 3) (.ap 3 7))) (.ap 4
  5) (.ap 0 4)) (.ap 9 1))) (.ap 5 1) (.ap 5 3)) (.split 10 (.ap 10 3) (.split 4 (.split 15 (.ap
  4 11) (.ap 10 5) (.split 18 (.split 17 (.ap 16 1) (.ap 14 3) (.split 19 (.ap 12 7) (.split 1
  (.split 9 (.split 5 (.ap 5 4) (.split 3 (.split 22 (.ap 4 9) (.split 23 (.ap 1 11) (.ap 5 9)
  (.ap 11 6)) (.ap 0 11)) (.ap 3 2) (.ap 0 3)) (.ap 5 6)) (.ap 9 5) (.ap 9 6)) (.ap 1 9) (.ap 1
  10)) (.ap 11 4))) (.ap 10 4) (.ap 15 3))) (.ap 4 3) (.ap 0 4)) (.ap 6 2)))) (.ap 14 6) (.split
  17 (.split 9 (.ap 9 4) (.split 5 (.split 19 (.ap 5 7) (.ap 9 5) (.split 15 (.ap 13 2) (.split
  3 (.split 1 (.ap 1 2) (.split 4 (.ap 3 1) (.ap 4 5) (.split 0 (.split 6 (.ap 0 6) (.split 10
  (.ap 3 7) (.ap 10 5) (.split 18 (.ap 16 1) (.split 22 (.ap 12 5) (.ap 6 8) (.split 23 (.ap 3
  10) (.ap 7 8) (.ap 19 2))) (.ap 10 8))) (.ap 4 2)) (.ap 0 7) (.ap 0 4))) (.ap 1 10)) (.ap 3 6)
  (.ap 3 8)) (.ap 11 4))) (.ap 5 2) (.ap 5 3)) (.split 10 (.ap 10 3) (.split 15 (.ap 13 2) (.ap
  10 5) (.ap 9 6)) (.ap 9 1))) (.ap 14 3) (.ap 8 9))))

private def cSub45 : Tree :=
  (.split 19 (.ap 13 3) (.split 9 (.split 2 (.ap 2 7) (.split 8 (.ap 8 4) (.ap 2 6) (.split 5
  (.ap 5 4) (.split 6 (.ap 6 3) (.ap 5 1) (.split 10 (.ap 10 3) (.split 1 (.split 4 (.split 15
  (.ap 9 3) (.ap 5 5) (.split 18 (.split 0 (.ap 0 9) (.ap 0 7) (.split 3 (.split 22 (.ap 4 9)
  (.split 23 (.ap 1 11) (.ap 5 9) (.split 17 (.ap 1 8) (.split 24 (.ap 12 6) (.ap 10 7) (.ap 6
  9)) (.ap 11 6))) (.ap 0 11)) (.ap 3 2) (.ap 0 3))) (.ap 2 8) (.ap 15 3))) (.ap 4 3) (.ap 4 2))
  (.ap 1 9) (.ap 1 10)) (.ap 6 2))) (.ap 5 3))) (.ap 2 9)) (.ap 9 5) (.split 10 (.ap 10 3)
  (.split 1 (.split 15 (.split 18 (.ap 12 3) (.ap 10 4) (.split 0 (.split 2 (.ap 0 1) (.split 4
  (.split 6 (.ap 0 6) (.ap 6 4) (.split 8 (.ap 0 8) (.ap 2 6) (.split 22 (.ap 4 9) (.split 24
  (.ap 0 12) (.ap 14 5) (.ap 18 3)) (.ap 18 2)))) (.ap 4 3) (.ap 4 7)) (.ap 2 9)) (.ap 0 7) (.ap
  0 9))) (.split 23 (.ap 1 11) (.ap 7 8) (.split 17 (.split 18 (.ap 16 1) (.ap 10 4) (.split 0
  (.split 2 (.ap 0 1) (.split 4 (.split 6 (.ap 0 6) (.ap 6 4) (.split 8 (.ap 0 8) (.ap 2 6)
  (.split 5 (.split 3 (.ap 1 2) (.split 22 (.ap 4 9) (.split 24 (.ap 0 12) (.ap 14 5) (.ap 18
  3)) (.ap 18 2)) (.ap 3 3)) (.ap 5 5) (.ap 5 3)))) (.ap 4 3) (.ap 4 7)) (.ap 2 9)) (.ap 0 7)
  (.ap 0 9))) (.ap 15 2) (.ap 11 6))) (.ap 9 6)) (.ap 1 9) (.ap 1 10)) (.ap 9 1))) (.ap 19 1))

private def cSub46 : Tree :=
  (.split 20 (.ap 12 4) cSub44 cSub45)

private def cSub47 : Tree :=
  (.split 15 (.split 18 (.ap 12 3) (.ap 14 2) (.split 25 (.split 1 (.ap 1 12) (.split 4 (.split
  0 (.split 24 (.ap 0 12) (.split 8 (.ap 4 4) (.ap 8 8) (.split 5 (.ap 5 10) (.split 6 (.ap 0 6)
  (.ap 5 1) (.split 9 (.ap 9 3) (.ap 1 4) (.split 3 (.split 19 (.ap 13 6) (.ap 14 5) (.split 17
  (.ap 13 2) (.split 10 (.split 20 (.ap 0 10) (.ap 16 4) (.ap 19 1)) (.ap 10 7) (.ap 6 2)) (.ap
  17 2))) (.ap 3 2) (.ap 3 3)))) (.ap 5 3))) (.ap 18 3)) (.ap 0 7) (.split 9 (.ap 9 3) (.split 5
  (.ap 5 10) (.ap 1 4) (.split 8 (.ap 4 4) (.ap 7 1) (.ap 5 3))) (.ap 0 9))) (.ap 1 3) (.ap 4
  7)) (.ap 1 10)) (.ap 7 9) (.ap 11 7))) (.ap 14 1) (.split 18 (.split 6 (.ap 6 6) (.split 8
  (.ap 8 5) (.ap 6 1) (.split 5 (.split 9 (.ap 5 4) (.split 19 (.ap 5 7) (.ap 9 5) (.ap 11 4))
  (.ap 9 6)) (.ap 5 1) (.ap 5 3))) (.split 24 (.ap 12 6) (.split 8 (.ap 8 5) (.ap 8 8) (.split 4
  (.split 19 (.split 5 (.ap 5 7) (.split 9 (.split 0 (.ap 0 9) (.ap 0 7) (.split 3 (.split 20
  (.ap 4 8) (.ap 16 4) (.split 2 (.ap 2 1) (.split 22 (.ap 4 9) (.split 10 (.split 1 (.ap 1 9)
  (.split 23 (.ap 3 10) (.ap 5 9) (.split 17 (.ap 3 7) (.split 25 (.ap 13 6) (.ap 7 9) (.ap 15
  5)) (.ap 11 6))) (.ap 1 10)) (.ap 10 6) (.ap 0 10)) (.ap 0 11)) (.ap 2 9))) (.ap 3 2) (.ap 0
  3))) (.ap 5 2) (.ap 9 6)) (.ap 5 3)) (.ap 14 5) (.ap 11 4)) (.ap 4 10) (.ap 4 2))) (.ap 6 9)))
  (.ap 14 2) (.ap 15 3)))

private def cSub48 : Tree :=
  (.split 16 cSub46 cSub47 (.ap 11 5))

private def cSub49 : Tree :=
  (.split 21 cSub43 (.ap 7 7) cSub48)

private def cSub50 : Tree :=
  (.split 2 (.ap 2 7) (.split 8 (.ap 8 4) (.ap 2 6) (.split 5 (.ap 5 4) (.split 6 (.ap 6 3)
  (.split 10 (.ap 10 3) (.ap 5 5) (.split 4 (.split 22 (.ap 4 9) (.ap 6 8) (.split 23 (.ap 9 7)
  (.ap 5 9) (.split 17 (.ap 9 4) (.split 19 (.ap 13 3) (.ap 15 2) (.split 20 (.ap 4 8) (.ap 14
  3) (.split 24 (.split 0 (.ap 0 12) (.split 1 (.split 3 (.split 18 (.ap 12 6) (.split 21 (.ap 3
  9) (.ap 15 3) (.ap 19 2)) (.ap 18 2)) (.ap 0 3) (.ap 3 8)) (.ap 0 1) (.ap 1 9)) (.ap 0 11))
  (.ap 6 9) (.ap 20 2)))) (.ap 11 6)))) (.ap 2 2) (.ap 4 3))) (.ap 6 1)) (.ap 5 3))) (.split 20
  (.ap 12 4) (.split 8 (.ap 8 4) (.ap 8 6) (.split 5 (.ap 5 4) (.split 6 (.ap 6 3) (.split 10
  (.ap 10 3) (.ap 10 5) (.split 4 (.split 17 (.ap 9 4) (.ap 14 3) (.split 22 (.ap 4 9) (.ap 6 8)
  (.split 23 (.ap 9 7) (.ap 5 9) (.ap 11 6)))) (.ap 4 1) (.ap 4 3))) (.ap 6 1)) (.ap 5 3))) (.ap
  2 9)))

private def cSub51 : Tree :=
  (.split 6 (.ap 6 3) (.split 5 (.ap 5 4) (.split 25 (.split 4 (.split 22 (.ap 4 9) (.ap 6 8)
  (.split 10 (.split 19 (.ap 13 6) (.split 17 (.ap 9 8) (.ap 15 2) (.split 23 (.split 3 (.ap 3
  10) (.split 0 (.split 1 (.ap 1 12) (.ap 1 2) (.split 18 (.ap 0 9) (.split 20 (.ap 0 10) (.ap
  18 1) (.split 2 (.ap 0 2) (.split 8 (.ap 4 4) (.ap 2 6) (.split 21 (.ap 21 2) (.ap 15 3) (.ap
  1 10))) (.ap 2 9))) (.ap 16 1))) (.ap 0 3) (.ap 0 11)) (.ap 3 4)) (.ap 5 9) (.ap 11 6))) (.ap
  16 3)) (.ap 5 5) (.ap 10 6))) (.ap 4 1) (.split 1 (.ap 1 12) (.split 3 (.split 8 (.ap 3 5)
  (.ap 1 7) (.split 10 (.split 21 (.ap 3 9) (.split 18 (.split 0 (.ap 0 9) (.split 2 (.ap 2 8)
  (.ap 0 1) (.split 23 (.ap 3 10) (.ap 5 9) (.split 17 (.ap 9 8) (.split 19 (.ap 13 6) (.ap 17
  2) (.split 20 (.split 22 (.ap 18 2) (.ap 6 8) (.ap 16 3)) (.ap 14 3) (.ap 2 9))) (.ap 11 6))))
  (.ap 0 8)) (.ap 15 3) (.ap 4 7)) (.ap 11 5)) (.ap 5 5) (.ap 4 6))) (.ap 1 2) (.ap 3 4)) (.ap 1
  3))) (.ap 5 10) (.ap 7 9)) (.split 17 (.ap 9 4) (.split 3 (.split 8 (.ap 3 5) (.split 21 (.ap
  3 9) (.split 25 (.split 1 (.ap 1 12) (.ap 1 7) (.split 4 (.split 2 (.ap 2 1) (.ap 2 6) (.split
  19 (.ap 13 6) (.ap 17 2) (.split 10 (.split 20 (.ap 4 8) (.ap 8 6) (.ap 2 9)) (.ap 6 4) (.ap 1
  9)))) (.ap 4 2) (.ap 1 3))) (.ap 17 4) (.ap 7 9)) (.ap 11 5)) (.ap 5 3)) (.split 25 (.split 19
  (.ap 13 6) (.ap 15 2) (.split 22 (.split 1 (.ap 1 12) (.split 2 (.ap 2 10) (.ap 1 1) (.split 8
  (.split 10 (.ap 8 2) (.ap 3 7) (.split 0 (.split 4 (.ap 4 9) (.split 18 (.ap 0 9) (.split 20
  (.split 21 (.ap 20 1) (.ap 15 3) (.ap 11 5)) (.ap 14 3) (.ap 2 9)) (.ap 2 8)) (.ap 4 6)) (.ap
  0 3) (.ap 0 5))) (.ap 1 7) (.ap 5 3))) (.split 4 (.ap 4 9) (.split 2 (.ap 2 10) (.ap 2 2)
  (.split 0 (.split 8 (.split 10 (.ap 8 2) (.ap 3 7) (.ap 1 9)) (.ap 4 2) (.ap 5 3)) (.ap 0 3)
  (.ap 0 1))) (.ap 1 3))) (.ap 6 8) (.ap 16 3))) (.ap 3 11) (.ap 7 9)) (.ap 3 4)) (.ap 5 6)))
  (.ap 6 5))

private def cSub52 : Tree :=
  (.split 16 cSub50 (.ap 14 1) cSub51)

private def cSub53 : Tree :=
  (.split 15 (.ap 9 3) cSub52 (.ap 7 4))

private def cSub54 : Tree :=
  (.split 4 (.split 20 (.ap 4 8) (.split 8 (.ap 3 5) (.ap 8 6) (.split 5 (.ap 3 1) (.split 23
  (.ap 3 10) (.ap 5 9) (.split 17 (.split 15 (.ap 13 2) (.split 10 (.ap 3 7) (.ap 10 5) (.split
  21 (.ap 3 9) (.ap 9 6) (.split 1 (.split 16 (.split 19 (.ap 13 3) (.ap 9 5) (.ap 19 2)) (.ap
  14 1) (.ap 11 5)) (.ap 1 4) (.ap 1 10)))) (.ap 7 8)) (.ap 14 3) (.ap 11 6))) (.ap 5 3)))
  (.split 2 (.ap 2 1) (.split 8 (.ap 3 5) (.ap 2 6) (.split 5 (.ap 3 1) (.split 23 (.ap 3 10)
  (.ap 5 9) (.split 26 (.split 15 (.ap 4 11) (.split 19 (.ap 12 7) (.ap 9 5) (.split 21 (.ap 3
  9) (.ap 9 6) (.ap 19 2))) (.ap 7 8)) (.ap 2 12) (.ap 20 3))) (.ap 5 3))) (.ap 2 9))) (.ap 4 5)
  (.split 15 (.split 18 (.ap 12 3) (.split 10 (.split 16 (.ap 10 3) (.ap 14 2) (.split 21 (.ap 3
  9) (.split 24 (.split 0 (.ap 0 12) (.ap 0 9) (.split 2 (.ap 2 11) (.split 6 (.ap 6 9) (.split
  8 (.ap 3 5) (.ap 2 6) (.ap 0 8)) (.ap 6 5)) (.ap 0 2))) (.ap 18 3) (.split 8 (.ap 3 5) (.split
  20 (.ap 10 5) (.ap 8 6) (.ap 16 4)) (.ap 8 8))) (.ap 11 5))) (.ap 10 4) (.ap 4 3)) (.ap 4 7))
  (.split 21 (.ap 3 9) (.ap 9 6) (.split 16 (.split 10 (.ap 10 3) (.split 8 (.ap 3 5) (.ap 8 1)
  (.split 5 (.split 1 (.ap 1 2) (.split 6 (.split 0 (.ap 0 6) (.split 18 (.ap 6 6) (.ap 0 9)
  (.ap 4 7)) (.ap 0 4)) (.ap 6 4) (.ap 4 2)) (.ap 1 10)) (.ap 5 5) (.ap 5 3))) (.ap 4 3)) (.ap
  14 1) (.ap 11 5))) (.ap 7 4)))

private def cSub55 : Tree :=
  (.split 15 (.split 25 (.split 19 (.ap 13 6) (.ap 9 5) (.split 17 (.ap 13 2) (.split 1 (.ap 1
  12) (.ap 1 8) (.split 4 (.split 6 (.split 10 (.split 20 (.ap 4 8) (.ap 14 3) (.split 2 (.ap 2
  4) (.split 8 (.ap 4 4) (.ap 2 6) (.split 5 (.ap 5 10) (.split 16 (.ap 4 6) (.ap 2 7) (.split 0
  (.ap 0 6) (.split 18 (.ap 6 6) (.ap 0 9) (.ap 16 2)) (.ap 0 8))) (.ap 5 3))) (.ap 2 9))) (.ap
  3 7) (.ap 1 9)) (.ap 3 3) (.ap 1 5)) (.ap 4 5) (.ap 1 3))) (.split 5 (.ap 5 10) (.split 1 (.ap
  1 12) (.ap 1 4) (.split 4 (.split 6 (.split 18 (.ap 6 6) (.split 0 (.ap 0 6) (.ap 0 9) (.split
  2 (.ap 2 2) (.split 8 (.ap 4 4) (.ap 2 6) (.split 10 (.split 16 (.ap 4 6) (.ap 2 7) (.ap 0 8))
  (.ap 2 8) (.ap 1 9))) (.ap 0 1))) (.ap 17 1)) (.ap 3 3) (.ap 1 5)) (.ap 4 5) (.ap 1 3))) (.ap
  5 6)))) (.ap 3 11) (.split 18 (.ap 12 3) (.split 16 (.split 10 (.ap 10 3) (.ap 10 4) (.split 4
  (.split 19 (.ap 13 3) (.ap 9 5) (.split 22 (.ap 4 9) (.ap 14 4) (.ap 19 3))) (.ap 4 5) (.ap 4
  3))) (.ap 14 2) (.ap 7 9)) (.ap 11 7))) (.ap 3 6) (.ap 7 4))

private def cSub56 : Tree :=
  (.split 3 cSub54 cSub55 (.ap 3 4))

private def cSub57 : Tree :=
  (.split 9 cSub53 cSub56 (.ap 7 2))

private def cSub58 : Tree :=
  (.split 7 cSub40 cSub49 cSub57)

private def cSub59 : Tree :=
  (.split 21 (.ap 13 4) (.ap 7 7) (.split 15 (.ap 13 2) (.split 9 (.ap 9 4) (.ap 9 3) (.split 2
  (.split 11 (.split 18 (.ap 2 8) (.ap 12 3) (.split 0 (.split 20 (.ap 0 10) (.split 4 (.ap 0 2)
  (.ap 4 8) (.split 23 (.ap 11 6) (.ap 7 8) (.ap 9 7))) (.ap 16 2)) (.ap 0 7) (.ap 0 9))) (.ap 7
  4) (.ap 11 5)) (.ap 2 5) (.ap 2 7))) (.split 9 (.ap 9 4) (.split 11 (.split 5 (.ap 5 6) (.ap 5
  2) (.split 24 (.ap 10 7) (.split 18 (.split 2 (.ap 2 8) (.ap 2 5) (.split 4 (.ap 4 7) (.ap 4
  10) (.split 0 (.split 3 (.ap 3 7) (.split 6 (.split 8 (.ap 8 5) (.ap 7 1) (.ap 2 3)) (.ap 6 3)
  (.ap 2 2)) (.ap 3 1)) (.ap 0 12) (.ap 0 2)))) (.ap 12 6) (.ap 15 3)) (.split 6 (.split 2 (.ap
  2 4) (.ap 2 5) (.split 8 (.ap 6 2) (.ap 7 1) (.ap 8 8))) (.ap 6 3) (.ap 6 9)))) (.ap 7 2) (.ap
  11 5)) (.ap 9 6))))

private def cSub60 : Tree :=
  (.split 18 (.split 2 (.ap 2 8) (.ap 2 5) (.split 8 (.ap 8 5) (.split 9 (.split 0 (.ap 0 9)
  (.ap 0 7) (.split 4 (.split 11 (.ap 4 7) (.ap 8 3) (.split 5 (.ap 5 4) (.split 6 (.split 3
  (.ap 3 3) (.ap 3 2) (.split 19 (.split 1 (.ap 1 9) (.split 15 (.split 20 (.ap 6 7) (.ap 8 6)
  (.ap 2 9)) (.ap 1 7) (.ap 15 1)) (.ap 1 1)) (.ap 5 7) (.ap 3 8))) (.ap 6 1) (.ap 6 5)) (.ap 5
  6))) (.ap 4 4) (.ap 0 2))) (.ap 7 1) (.ap 2 7)) (.split 0 (.split 5 (.ap 0 5) (.split 9 (.ap 0
  9) (.ap 5 2) (.ap 2 7)) (.ap 2 3)) (.ap 0 7) (.ap 0 8)))) (.split 15 (.split 24 (.split 2 (.ap
  2 11) (.ap 2 5) (.split 6 (.ap 6 9) (.ap 6 6) (.split 11 (.ap 11 2) (.split 4 (.split 9
  (.split 3 (.ap 3 6) (.ap 3 4) (.split 0 (.split 8 (.ap 0 4) (.ap 8 3) (.split 5 (.ap 5 5)
  (.split 21 (.ap 9 6) (.ap 7 7) (.split 19 (.split 1 (.ap 1 9) (.split 22 (.ap 4 9) (.ap 14 4)
  (.split 20 (.ap 0 10) (.split 23 (.ap 15 4) (.ap 1 11) (.ap 21 1)) (.ap 20 1))) (.ap 1 1))
  (.ap 5 7) (.ap 17 2))) (.ap 2 3))) (.ap 0 7) (.ap 0 3))) (.ap 7 2) (.ap 2 7)) (.ap 4 7) (.ap 2
  2)) (.ap 6 5)))) (.ap 12 6) (.split 20 (.ap 10 5) (.split 8 (.split 6 (.ap 6 2) (.ap 6 6)
  (.split 11 (.ap 11 2) (.split 3 (.ap 3 5) (.ap 3 4) (.split 0 (.split 4 (.ap 0 4) (.ap 4 8)
  (.split 2 (.split 5 (.ap 5 5) (.split 9 (.ap 8 1) (.ap 7 2) (.ap 3 3)) (.ap 4 1)) (.ap 2 9)
  (.ap 2 2))) (.ap 0 7) (.ap 0 3))) (.ap 6 5))) (.ap 8 6) (.ap 8 8)) (.ap 16 4))) (.ap 12 3)
  (.ap 15 1)) (.ap 16 1))

private def cSub61 : Tree :=
  (.split 17 cSub59 (.ap 7 5) cSub60)

private def cSub62 : Tree :=
  (.split 5 (.split 9 (.ap 5 4) (.ap 9 5) (.split 15 (.ap 5 10) (.split 11 (.split 8 (.ap 5 3)
  (.split 1 (.ap 1 12) (.ap 1 7) (.split 2 (.split 4 (.split 17 (.ap 5 6) (.ap 15 2) (.ap 1 8))
  (.ap 4 4) (.ap 1 3)) (.ap 2 6) (.ap 2 7))) (.ap 7 1)) (.ap 11 4) (.ap 7 2)) (.split 21 (.ap 5
  8) (.split 3 (.split 8 (.ap 3 5) (.split 2 (.split 4 (.ap 3 1) (.ap 4 4) (.split 1 (.ap 1 12)
  (.split 11 (.split 17 (.ap 3 7) (.ap 17 2) (.ap 15 1)) (.ap 1 10) (.ap 7 4)) (.ap 1 3))) (.ap
  2 6) (.ap 2 7)) (.ap 7 1)) (.ap 3 9) (.ap 3 6)) (.ap 9 6)))) (.ap 5 7) (.split 9 (.split 17
  (.ap 9 8) (.split 11 (.ap 9 2) (.ap 11 3) (.split 8 (.ap 8 1) (.split 15 (.split 3 (.ap 3 6)
  (.split 20 (.ap 15 5) (.ap 8 6) (.split 2 (.split 6 (.ap 2 4) (.split 18 (.ap 2 8) (.ap 6 6)
  (.ap 16 2)) (.ap 6 5)) (.ap 2 6) (.ap 2 9))) (.ap 3 4)) (.ap 15 2) (.ap 7 4)) (.ap 5 3)))
  (.split 11 (.ap 9 2) (.split 3 (.split 6 (.ap 3 3) (.split 1 (.ap 1 12) (.ap 1 5) (.split 8
  (.ap 3 5) (.ap 8 3) (.split 0 (.split 15 (.ap 3 6) (.ap 11 4) (.ap 1 7)) (.ap 0 6) (.ap 0
  8)))) (.ap 5 1)) (.ap 3 8) (.ap 3 2)) (.ap 5 6))) (.ap 9 5) (.ap 5 2)))

private def cSub63 : Tree :=
  (.split 8 (.split 9 (.ap 8 1) (.ap 4 5) (.split 5 (.split 2 (.ap 2 3) (.split 0 (.ap 0 5) (.ap
  0 2) (.split 3 (.ap 3 5) (.ap 2 1) (.split 6 (.ap 6 2) (.ap 2 2) (.ap 3 3)))) (.ap 2 7))
  (.split 3 (.ap 3 5) (.ap 3 1) (.split 6 (.ap 6 2) (.ap 4 1) (.ap 3 3))) (.ap 5 2))) (.ap 4 4)
  (.split 9 (.split 24 (.split 20 (.ap 20 2) (.ap 4 8) (.split 17 (.ap 9 8) (.split 11 (.ap 9 2)
  (.ap 11 3) (.split 2 (.ap 2 11) (.split 0 (.split 3 (.split 5 (.ap 0 5) (.split 6 (.ap 3 3)
  (.ap 2 2) (.ap 6 5)) (.ap 5 3)) (.ap 2 1) (.ap 3 8)) (.ap 0 2) (.ap 0 8)) (.ap 2 9))) (.split
  23 (.ap 23 1) (.split 1 (.ap 1 12) (.ap 1 11) (.split 5 (.ap 5 4) (.ap 5 9) (.split 2 (.ap 2
  11) (.split 0 (.split 3 (.split 6 (.ap 3 3) (.ap 2 2) (.ap 6 1)) (.ap 2 1) (.ap 3 2)) (.ap 0
  2) (.ap 0 8)) (.ap 2 3)))) (.ap 17 3)))) (.ap 4 10) (.ap 8 8)) (.ap 4 5) (.ap 7 1)))

private def cSub64 : Tree :=
  (.split 21 (.ap 21 2) (.split 3 (.ap 3 10) (.ap 3 9) (.split 11 (.split 15 (.ap 11 2) (.split
  9 (.ap 9 2) (.ap 9 6) (.split 8 (.split 5 (.ap 5 3) (.split 6 (.ap 6 2) (.split 0 (.ap 0 11)
  (.ap 0 6) (.split 18 (.ap 11 7) (.ap 6 6) (.ap 0 9))) (.ap 3 3)) (.ap 5 2)) (.ap 1 7) (.ap 7
  1))) (.split 9 (.ap 9 2) (.split 5 (.split 17 (.ap 11 6) (.ap 1 8) (.ap 15 2)) (.ap 1 4) (.ap
  3 2)) (.ap 3 6))) (.ap 1 10) (.ap 3 8))) (.split 11 (.split 17 (.ap 11 6) (.split 9 (.ap 9 2)
  (.ap 1 8) (.split 15 (.ap 11 2) (.split 8 (.split 5 (.ap 5 3) (.split 3 (.ap 3 10) (.ap 1 2)
  (.split 6 (.ap 6 2) (.split 0 (.ap 0 11) (.ap 0 6) (.split 18 (.ap 11 7) (.ap 6 6) (.ap 0 9)))
  (.ap 3 3))) (.ap 5 2)) (.ap 1 7) (.ap 7 1)) (.ap 9 6))) (.ap 17 2)) (.split 17 (.split 20 (.ap
  17 3) (.split 26 (.split 8 (.ap 8 9) (.ap 8 6) (.split 0 (.ap 0 13) (.split 6 (.split 2 (.ap 2
  4) (.ap 2 9) (.split 3 (.ap 3 10) (.split 5 (.split 9 (.ap 9 8) (.split 15 (.ap 5 10) (.ap 3
  6) (.split 18 (.ap 10 8) (.ap 0 9) (.ap 15 3))) (.ap 2 7)) (.ap 1 2) (.ap 2 3)) (.ap 2 1)))
  (.ap 0 6) (.ap 4 2)) (.ap 0 8))) (.ap 14 6) (.ap 16 5)) (.ap 19 1)) (.ap 11 3) (.ap 17 2))
  (.ap 11 5)))

private def cSub65 : Tree :=
  (.split 15 (.split 17 (.ap 13 2) (.split 9 (.split 11 (.ap 11 2) (.ap 11 3) (.split 3 (.ap 3
  6) (.split 5 (.ap 5 10) (.ap 1 2) (.split 8 (.ap 8 7) (.split 20 (.ap 15 5) (.ap 8 6) (.split
  2 (.split 6 (.ap 2 4) (.split 18 (.ap 2 8) (.ap 6 6) (.ap 4 7)) (.ap 6 5)) (.ap 2 6) (.ap 2
  9))) (.ap 5 3))) (.ap 3 8))) (.ap 1 8) (.ap 9 7)) (.split 11 (.ap 11 2) (.split 8 (.ap 8 7)
  (.ap 8 3) (.split 6 (.split 20 (.ap 6 7) (.split 2 (.ap 2 4) (.ap 2 9) (.split 5 (.ap 5 10)
  (.split 3 (.split 0 (.ap 0 3) (.split 9 (.ap 3 6) (.ap 1 4) (.ap 9 7)) (.ap 0 8)) (.ap 1 2)
  (.ap 2 1)) (.ap 2 3))) (.ap 17 3)) (.ap 1 5) (.ap 4 2))) (.ap 11 6))) (.split 9 (.split 8 (.ap
  8 1) (.ap 1 7) (.split 0 (.split 18 (.ap 0 9) (.ap 12 3) (.split 11 (.ap 0 11) (.split 6
  (.split 17 (.ap 9 8) (.ap 11 3) (.ap 17 1)) (.ap 1 5) (.ap 4 2)) (.ap 4 7))) (.split 6 (.split
  2 (.ap 2 4) (.ap 0 1) (.split 3 (.ap 3 3) (.split 5 (.ap 5 4) (.ap 1 2) (.ap 2 3)) (.ap 2 1)))
  (.ap 0 6) (.ap 4 2)) (.ap 0 8))) (.ap 9 3) (.ap 9 7)) (.ap 7 8))

private def cSub66 : Tree :=
  (.split 23 cSub64 (.ap 1 11) cSub65)

private def cSub67 : Tree :=
  (.split 1 (.ap 1 12) cSub66 (.ap 1 3))

private def cSub68 : Tree :=
  (.split 4 (.ap 4 9) cSub63 cSub67)

private def cSub69 : Tree :=
  (.split 18 (.split 2 (.ap 2 8) (.ap 2 10) (.split 11 (.ap 11 7) (.split 8 (.ap 8 5) (.ap 8 3)
  (.split 0 (.split 5 (.ap 0 5) (.split 6 (.split 9 (.ap 0 9) (.split 1 (.ap 1 12) (.ap 1 4)
  (.split 3 (.ap 0 3) (.split 4 (.split 15 (.split 17 (.ap 13 2) (.ap 5 6) (.split 21 (.ap 15 3)
  (.ap 3 9) (.ap 17 2))) (.ap 3 6) (.ap 1 7)) (.ap 4 5) (.ap 1 3)) (.ap 1 1))) (.ap 2 7)) (.ap 6
  8) (.ap 6 1)) (.ap 2 3)) (.ap 0 11) (.ap 0 8))) (.split 6 (.split 20 (.ap 6 7) (.split 8 (.ap
  8 5) (.ap 8 6) (.split 21 (.split 5 (.ap 5 8) (.split 15 (.ap 15 3) (.split 9 (.split 0 (.ap 0
  9) (.split 3 (.ap 3 3) (.split 1 (.ap 1 12) (.ap 1 2) (.split 4 (.split 17 (.ap 9 8) (.ap 12
  5) (.split 23 (.ap 13 5) (.ap 5 9) (.ap 11 6))) (.ap 4 8) (.ap 1 3))) (.ap 3 8)) (.ap 0 8))
  (.ap 9 3) (.ap 2 7)) (.ap 11 4)) (.ap 5 3)) (.ap 20 1) (.ap 11 5))) (.ap 2 9)) (.ap 6 8) (.ap
  6 5)))) (.ap 14 4) (.split 17 (.split 21 (.ap 17 4) (.split 3 (.ap 3 7) (.ap 3 9) (.split 20
  (.split 6 (.ap 6 7) (.ap 6 8) (.split 0 (.ap 0 10) (.split 9 (.ap 9 8) (.split 11 (.split 2
  (.ap 2 9) (.ap 2 10) (.split 1 (.ap 1 12) (.split 4 (.split 5 (.ap 5 6) (.ap 1 4) (.ap 3 2))
  (.ap 4 5) (.ap 2 2)) (.ap 1 1))) (.ap 0 11) (.ap 3 8)) (.ap 3 3)) (.ap 0 3))) (.ap 20 1) (.ap
  16 2))) (.split 15 (.ap 13 2) (.split 9 (.ap 9 8) (.ap 9 3) (.split 2 (.split 6 (.ap 2 4) (.ap
  6 8) (.split 3 (.ap 3 7) (.split 8 (.split 5 (.ap 2 3) (.split 1 (.ap 1 12) (.ap 1 2) (.split
  4 (.split 0 (.ap 0 4) (.split 11 (.split 20 (.ap 2 9) (.split 23 (.ap 11 6) (.ap 5 9) (.ap 9
  7)) (.ap 16 2)) (.ap 0 11) (.ap 1 10)) (.ap 0 9)) (.ap 3 1) (.ap 1 3))) (.ap 5 2)) (.ap 8 7)
  (.ap 7 1)) (.ap 3 3))) (.ap 2 10) (.ap 2 7))) (.ap 15 3))) (.ap 12 5) (.ap 17 1)))

private def cSub70 : Tree :=
  (.split 22 cSub68 cSub69 (.ap 16 3))

private def cSub71 : Tree :=
  (.split 19 (.ap 13 6) cSub62 cSub70)

private def cSub72 : Tree :=
  (.split 8 (.ap 3 5) (.split 11 (.split 9 (.ap 9 2) (.split 15 (.ap 11 2) (.ap 9 3) (.split 17
  (.ap 3 7) (.ap 9 8) (.ap 15 1))) (.split 2 (.split 4 (.ap 2 1) (.ap 4 4) (.split 1 (.ap 1 1)
  (.split 15 (.ap 11 2) (.ap 1 7) (.split 17 (.ap 3 7) (.split 20 (.ap 2 9) (.ap 8 6) (.split 18
  (.ap 2 8) (.split 6 (.ap 2 4) (.ap 6 6) (.split 19 (.ap 3 8) (.ap 17 1) (.split 21 (.split 5
  (.ap 5 8) (.split 22 (.split 23 (.ap 3 10) (.ap 1 11) (.ap 7 8)) (.ap 12 5) (.ap 16 3)) (.ap 5
  2)) (.ap 17 4) (.ap 9 6)))) (.ap 16 2))) (.ap 15 1))) (.ap 1 3))) (.ap 2 6) (.ap 2 7))) (.ap 8
  3) (.split 20 (.split 6 (.ap 6 7) (.split 0 (.ap 0 10) (.ap 0 6) (.split 9 (.split 15 (.ap 3
  6) (.split 5 (.ap 5 4) (.ap 5 10) (.split 17 (.ap 3 7) (.split 21 (.split 19 (.ap 19 1) (.ap
  15 2) (.split 22 (.ap 20 1) (.ap 6 8) (.ap 0 11))) (.ap 17 4) (.ap 11 5)) (.ap 5 6))) (.ap 7
  4)) (.ap 6 3) (.ap 7 2))) (.ap 6 5)) (.ap 8 6) (.split 2 (.split 4 (.ap 2 1) (.ap 4 4) (.split
  1 (.ap 1 1) (.split 6 (.ap 2 4) (.split 9 (.split 15 (.ap 3 6) (.ap 1 7) (.ap 7 4)) (.ap 6 3)
  (.ap 7 2)) (.ap 6 5)) (.ap 1 3))) (.ap 2 6) (.ap 2 9)))) (.split 9 (.split 6 (.ap 3 3) (.split
  0 (.split 18 (.ap 0 9) (.ap 6 6) (.split 17 (.ap 3 7) (.split 11 (.ap 9 2) (.ap 11 3) (.split
  5 (.ap 0 5) (.split 4 (.split 15 (.ap 3 6) (.ap 5 10) (.ap 7 4)) (.ap 4 1) (.ap 4 7)) (.ap 5
  3))) (.ap 16 1))) (.ap 0 6) (.ap 0 8)) (.ap 6 1)) (.split 6 (.split 0 (.ap 0 3) (.split 17
  (.ap 3 7) (.ap 9 8) (.split 15 (.split 18 (.split 24 (.ap 6 9) (.ap 0 12) (.ap 8 8)) (.ap 0 9)
  (.ap 16 1)) (.ap 9 3) (.ap 15 1))) (.ap 0 8)) (.ap 6 3) (.ap 6 1)) (.ap 7 1)))

private def cSub73 : Tree :=
  (.split 5 (.split 9 (.ap 5 4) (.split 15 (.ap 5 5) (.ap 9 3) (.split 17 (.split 11 (.ap 5 6)
  (.split 0 (.ap 0 5) (.split 24 (.ap 10 7) (.ap 0 12) (.split 6 (.split 4 (.ap 4 1) (.ap 4 5)
  (.split 2 (.ap 2 4) (.split 1 (.split 8 (.ap 6 2) (.ap 2 6) (.ap 8 8)) (.ap 0 1) (.ap 1 3))
  (.ap 2 1))) (.ap 0 6) (.ap 6 9))) (.split 6 (.split 4 (.ap 4 1) (.ap 4 5) (.split 2 (.ap 2 4)
  (.split 8 (.ap 6 2) (.ap 2 6) (.ap 0 8)) (.ap 0 2))) (.ap 6 3) (.ap 0 3))) (.ap 7 4)) (.ap 9
  8) (.ap 15 1))) (.split 15 (.ap 5 5) (.split 6 (.split 2 (.ap 2 4) (.split 8 (.ap 6 2) (.ap 2
  6) (.ap 7 1)) (.ap 2 7)) (.split 0 (.ap 0 5) (.ap 0 6) (.split 18 (.split 2 (.ap 2 8) (.split
  8 (.ap 8 5) (.ap 2 6) (.ap 0 8)) (.ap 2 7)) (.ap 6 6) (.ap 0 9))) (.ap 3 3)) (.ap 3 6)))
  (.split 15 (.split 11 (.ap 11 2) (.split 17 (.ap 13 2) (.ap 5 6) (.split 18 (.split 8 (.ap 8
  5) (.ap 8 3) (.split 23 (.ap 13 5) (.ap 5 9) (.split 20 (.ap 10 5) (.split 2 (.ap 2 8) (.ap 2
  9) (.split 4 (.split 26 (.ap 4 11) (.ap 14 6) (.ap 8 9)) (.ap 4 8) (.ap 2 1))) (.ap 17 3))))
  (.ap 11 7) (.ap 16 1))) (.ap 3 4)) (.ap 5 10) (.split 23 (.split 9 (.split 11 (.ap 9 2)
  (.split 8 (.ap 8 1) (.ap 8 3) (.split 17 (.ap 9 4) (.ap 5 6) (.ap 15 1))) (.ap 7 4)) (.split
  17 (.split 11 (.ap 11 6) (.split 18 (.ap 13 5) (.ap 11 7) (.split 20 (.ap 17 3) (.split 21
  (.ap 13 4) (.split 6 (.split 2 (.ap 2 4) (.ap 2 9) (.split 1 (.split 4 (.split 8 (.ap 6 2)
  (.ap 8 6) (.split 19 (.ap 1 9) (.ap 5 7) (.split 22 (.ap 4 9) (.ap 20 1) (.ap 8 7)))) (.ap 4
  8) (.ap 2 1)) (.ap 1 10) (.ap 1 1))) (.ap 6 3) (.split 8 (.split 24 (.ap 10 7) (.split 0
  (.split 4 (.ap 0 4) (.ap 4 10) (.split 1 (.split 2 (.ap 0 1) (.ap 2 9) (.ap 2 2)) (.ap 1 10)
  (.ap 1 3))) (.ap 0 12) (.ap 0 3)) (.ap 6 9)) (.ap 8 6) (.ap 6 1))) (.ap 15 3)) (.ap 16 2)))
  (.ap 7 4)) (.ap 9 8) (.ap 15 1)) (.ap 3 6)) (.ap 5 9) (.ap 7 8))) (.ap 3 2))

private def cSub74 : Tree :=
  (.split 3 cSub72 (.ap 3 11) cSub73)

private def cSub75 : Tree :=
  (.split 25 cSub71 cSub74 (.ap 7 9))

private def cSub76 : Tree :=
  (.split 7 (.ap 7 3) cSub61 cSub75)

private def cSub77 : Tree :=
  (.split 16 (.ap 10 3) (.ap 12 2) cSub76)

private def cSub78 : Tree :=
  (.split 9 (.split 5 (.ap 5 4) (.ap 5 7) (.split 11 (.ap 9 2) (.split 15 (.split 3 (.ap 3 6)
  (.ap 3 8) (.split 17 (.ap 9 4) (.ap 11 3) (.ap 3 7))) (.ap 11 4) (.ap 5 5)) (.split 17 (.ap 9
  4) (.split 15 (.split 21 (.ap 9 6) (.ap 17 2) (.split 20 (.split 18 (.ap 16 2) (.ap 17 1)
  (.split 2 (.ap 2 7) (.split 8 (.split 0 (.ap 0 8) (.split 1 (.ap 1 7) (.ap 0 1) (.ap 1 10))
  (.ap 0 5)) (.ap 2 6) (.ap 5 3)) (.ap 2 8))) (.ap 14 3) (.split 2 (.ap 2 7) (.split 8 (.split 0
  (.ap 0 8) (.split 1 (.ap 1 7) (.ap 0 1) (.ap 1 10)) (.ap 0 10)) (.ap 2 6) (.ap 5 3)) (.ap 2
  9)))) (.ap 15 2) (.ap 5 5)) (.ap 5 6)))) (.ap 9 5) (.split 8 (.split 24 (.ap 8 8) (.ap 14 5)
  (.split 11 (.split 5 (.ap 5 3) (.ap 5 7) (.split 0 (.ap 0 8) (.split 6 (.ap 6 5) (.ap 0 6)
  (.split 3 (.ap 3 5) (.split 7 (.split 1 (.ap 1 6) (.split 2 (.split 15 (.ap 7 4) (.split 17
  (.split 18 (.ap 8 5) (.ap 12 3) (.split 21 (.ap 11 5) (.ap 3 9) (.ap 18 3))) (.ap 15 2) (.ap
  10 7)) (.ap 6 9)) (.ap 1 1) (.ap 2 4)) (.ap 1 4)) (.ap 0 7) (.ap 5 2)) (.ap 3 3))) (.ap 0 5)))
  (.split 3 (.ap 3 5) (.ap 3 8) (.split 15 (.split 17 (.ap 13 2) (.ap 11 3) (.ap 10 7)) (.ap 11
  4) (.ap 3 6))) (.ap 9 1))) (.split 11 (.split 2 (.split 20 (.ap 2 9) (.ap 8 6) (.split 15 (.ap
  11 2) (.split 24 (.ap 2 11) (.ap 14 5) (.split 17 (.split 5 (.ap 5 6) (.ap 5 7) (.split 1
  (.split 0 (.ap 0 1) (.split 6 (.ap 6 5) (.ap 0 6) (.split 3 (.ap 1 1) (.split 4 (.split 7 (.ap
  1 6) (.ap 0 7) (.ap 5 2)) (.ap 4 4) (.ap 4 1)) (.ap 3 3))) (.ap 0 10)) (.ap 1 7) (.ap 1 4)))
  (.ap 15 2) (.ap 10 7))) (.ap 10 5))) (.ap 2 6) (.split 6 (.ap 6 5) (.split 18 (.split 4 (.ap 4
  7) (.ap 4 4) (.split 0 (.split 7 (.split 3 (.ap 3 4) (.split 20 (.ap 16 2) (.ap 8 6) (.split
  15 (.ap 7 4) (.split 1 (.ap 1 6) (.ap 1 7) (.split 5 (.split 17 (.ap 5 6) (.ap 15 2) (.ap 1
  8)) (.ap 5 7) (.ap 1 4))) (.ap 10 5))) (.ap 2 1)) (.ap 6 1) (.ap 4 3)) (.ap 0 6) (.ap 0 2)))
  (.ap 6 6) (.ap 2 8)) (.ap 2 4))) (.ap 8 3) (.ap 9 1)) (.ap 8 1)))

private def cSub79 : Tree :=
  (.split 17 (.split 21 (.ap 13 4) (.ap 7 7) (.split 9 (.ap 1 8) (.split 15 (.ap 13 2) (.ap 9 3)
  (.split 5 (.split 11 (.ap 5 6) (.ap 7 2) (.ap 11 4)) (.ap 5 2) (.ap 5 5))) (.split 15 (.ap 13
  2) (.split 11 (.split 18 (.ap 16 1) (.ap 12 3) (.split 0 (.split 2 (.ap 0 1) (.ap 2 5) (.ap 2
  8)) (.ap 0 7) (.ap 0 9))) (.ap 7 4) (.ap 9 1)) (.ap 9 6)))) (.ap 7 5) (.split 21 (.split 15
  (.split 18 (.ap 15 3) (.split 24 (.split 2 (.ap 2 11) (.ap 2 5) (.split 6 (.ap 6 9) (.ap 6 6)
  (.ap 2 4))) (.ap 12 6) (.ap 10 7)) (.ap 17 1)) (.split 11 (.ap 1 10) (.ap 7 4) (.split 5 (.ap
  5 8) (.split 3 (.split 2 (.ap 1 1) (.ap 2 5) (.split 6 (.split 0 (.ap 0 3) (.ap 0 7) (.split 9
  (.ap 3 3) (.ap 9 3) (.ap 9 1))) (.ap 5 1) (.ap 2 4))) (.ap 3 2) (.ap 3 8)) (.ap 5 6))) (.ap 15
  2)) (.ap 7 7) (.ap 17 2)))

private def cSub80 : Tree :=
  (.split 17 (.split 18 (.ap 16 1) (.ap 14 4) (.split 2 (.split 6 (.ap 2 2) (.ap 6 8) (.split 0
  (.ap 0 2) (.split 24 (.ap 2 11) (.ap 0 12) (.split 15 (.ap 13 2) (.split 8 (.split 5 (.ap 2 3)
  (.split 9 (.ap 1 8) (.ap 9 3) (.split 3 (.ap 3 5) (.split 11 (.split 20 (.ap 2 9) (.split 21
  (.ap 1 10) (.ap 3 9) (.ap 18 3)) (.ap 18 1)) (.ap 0 11) (.ap 7 2)) (.ap 3 3))) (.ap 5 1)) (.ap
  8 7) (.ap 6 2)) (.ap 6 9))) (.split 3 (.ap 2 1) (.split 9 (.ap 1 8) (.split 15 (.ap 13 2) (.ap
  3 6) (.split 21 (.ap 13 4) (.ap 3 9) (.ap 15 3))) (.ap 0 9)) (.ap 0 3)))) (.ap 2 10) (.ap 2
  8))) (.ap 12 5) (.split 18 (.split 23 (.ap 13 5) (.split 21 (.split 5 (.ap 5 8) (.ap 5 9)
  (.split 6 (.split 2 (.ap 2 2) (.ap 2 10) (.split 8 (.ap 8 5) (.split 11 (.ap 1 10) (.ap 8 3)
  (.ap 5 6)) (.ap 2 3))) (.ap 6 8) (.ap 5 1))) (.ap 21 1) (.ap 17 2)) (.split 11 (.ap 4 7)
  (.split 8 (.ap 8 5) (.ap 8 3) (.split 6 (.split 2 (.ap 2 2) (.ap 2 10) (.split 5 (.ap 4 1)
  (.split 20 (.ap 6 7) (.split 21 (.split 15 (.ap 15 3) (.split 9 (.split 0 (.ap 0 9) (.ap 0 11)
  (.split 3 (.ap 3 3) (.split 24 (.ap 18 3) (.ap 20 2) (.ap 10 7)) (.ap 3 7))) (.ap 9 3) (.ap 8
  1)) (.ap 7 8)) (.ap 20 1) (.ap 19 2)) (.ap 17 3)) (.ap 2 3))) (.ap 6 8) (.ap 6 2))) (.ap 11
  6))) (.ap 14 4) (.ap 17 1)))

private def cSub81 : Tree :=
  (.split 25 (.ap 1 12) (.split 3 (.split 5 (.ap 1 2) (.split 23 (.ap 3 10) (.ap 5 9) (.split 15
  (.split 11 (.ap 11 2) (.split 8 (.ap 1 7) (.ap 8 3) (.split 9 (.ap 3 6) (.split 6 (.split 17
  (.ap 13 2) (.ap 9 8) (.split 18 (.split 20 (.ap 6 7) (.split 2 (.ap 2 2) (.ap 2 9) (.split 21
  (.ap 15 3) (.split 24 (.ap 6 9) (.split 0 (.ap 0 3) (.ap 0 12) (.split 26 (.ap 4 11) (.ap 14
  6) (.ap 8 9))) (.ap 10 7)) (.ap 19 2))) (.ap 17 3)) (.ap 11 7) (.ap 17 1))) (.ap 6 3) (.ap 6
  2)) (.ap 8 1))) (.split 9 (.ap 3 6) (.split 17 (.ap 13 2) (.ap 9 8) (.ap 11 6)) (.ap 7 2)))
  (.ap 5 10) (.ap 7 8))) (.split 9 (.split 6 (.ap 3 3) (.split 0 (.split 15 (.ap 3 6) (.split 18
  (.ap 0 9) (.ap 6 6) (.split 2 (.ap 2 7) (.split 8 (.ap 0 8) (.ap 2 6) (.split 11 (.ap 9 2)
  (.split 17 (.ap 1 8) (.ap 11 3) (.ap 17 1)) (.ap 5 3))) (.ap 2 8))) (.ap 5 5)) (.ap 0 6) (.ap
  0 5)) (.ap 5 1)) (.split 6 (.split 0 (.ap 0 3) (.split 15 (.split 17 (.ap 13 2) (.ap 9 8)
  (.split 11 (.ap 6 5) (.split 8 (.ap 1 7) (.ap 8 3) (.split 2 (.ap 2 2) (.split 18 (.split 20
  (.ap 6 7) (.ap 2 9) (.split 21 (.ap 15 3) (.split 23 (.ap 3 10) (.ap 21 2) (.ap 17 3)) (.ap 17
  2))) (.ap 0 9) (.ap 17 1)) (.ap 2 3))) (.ap 5 6))) (.ap 9 3) (.ap 5 5)) (.ap 0 5)) (.ap 6 3)
  (.ap 5 1)) (.ap 5 2))) (.ap 3 11) (.split 11 (.split 17 (.split 5 (.ap 5 6) (.split 15 (.ap 13
  2) (.ap 5 10) (.split 9 (.ap 1 8) (.split 6 (.ap 6 5) (.ap 6 3) (.split 23 (.ap 11 6) (.ap 5
  9) (.ap 7 8))) (.ap 3 6))) (.ap 3 2)) (.split 9 (.ap 9 2) (.ap 9 8) (.split 6 (.ap 6 5)
  (.split 15 (.ap 11 2) (.split 5 (.split 8 (.ap 5 3) (.split 18 (.ap 4 7) (.ap 6 6) (.split 0
  (.split 2 (.ap 0 2) (.ap 2 6) (.ap 2 8)) (.ap 0 6) (.ap 0 9))) (.ap 8 1)) (.ap 5 10) (.ap 5
  2)) (.ap 3 6)) (.ap 3 3))) (.ap 3 7)) (.split 17 (.split 18 (.ap 16 1) (.ap 11 7) (.split 26
  (.split 8 (.ap 8 9) (.ap 8 3) (.split 6 (.ap 6 10) (.split 0 (.ap 0 13) (.ap 0 6) (.split 9
  (.ap 1 8) (.ap 6 3) (.ap 0 9))) (.ap 6 2))) (.split 2 (.split 20 (.split 24 (.ap 2 11) (.ap 24
  1) (.split 21 (.ap 13 4) (.split 23 (.ap 17 3) (.ap 21 2) (.ap 22 1)) (.ap 18 3))) (.ap 14 6)
  (.ap 18 2)) (.ap 2 12) (.ap 2 8)) (.ap 10 8))) (.ap 11 3) (.ap 3 7)) (.ap 3 8))) (.ap 19 3))

private def cSub82 : Tree :=
  (.split 22 (.ap 4 9) cSub80 cSub81)

private def cSub83 : Tree :=
  (.split 8 (.split 24 (.ap 8 8) (.ap 4 10) (.split 15 (.ap 1 7) (.split 18 (.ap 8 5) (.ap 12 3)
  (.split 20 (.split 26 (.split 17 (.ap 8 9) (.split 21 (.ap 16 5) (.split 3 (.ap 3 5) (.ap 3 9)
  (.split 11 (.split 2 (.ap 2 9) (.split 0 (.ap 0 13) (.ap 0 2) (.split 5 (.ap 5 3) (.split 6
  (.ap 6 10) (.ap 2 2) (.ap 0 3)) (.ap 0 5))) (.ap 2 8)) (.ap 11 3) (.ap 3 8))) (.ap 18 3)) (.ap
  10 7)) (.ap 4 11) (.ap 10 8)) (.ap 4 8) (.ap 18 1))) (.split 20 (.split 6 (.ap 6 7) (.split 0
  (.ap 0 8) (.ap 0 6) (.split 5 (.split 2 (.ap 2 3) (.ap 2 2) (.split 9 (.ap 5 4) (.ap 4 5)
  (.split 3 (.ap 3 5) (.split 11 (.ap 5 3) (.split 17 (.split 18 (.ap 8 5) (.ap 4 7) (.ap 0 9))
  (.ap 11 3) (.ap 10 7)) (.ap 11 4)) (.ap 3 6)))) (.ap 4 1) (.ap 5 5))) (.ap 6 9)) (.ap 4 8)
  (.ap 10 5)))) (.ap 4 4) (.split 9 (.split 11 (.ap 9 2) (.split 17 (.ap 1 8) (.ap 11 3) (.split
  18 (.split 20 (.ap 16 2) (.ap 4 8) (.split 0 (.ap 0 9) (.split 2 (.ap 2 7) (.ap 0 2) (.split 5
  (.ap 5 4) (.split 3 (.split 6 (.ap 3 3) (.ap 0 6) (.ap 2 4)) (.ap 3 1) (.ap 3 7)) (.ap 2 3)))
  (.ap 0 10))) (.ap 4 7) (.ap 17 1))) (.split 5 (.ap 5 4) (.split 3 (.split 6 (.ap 3 3) (.ap 4
  1) (.ap 6 2)) (.ap 3 1) (.ap 3 8)) (.ap 5 3))) (.ap 4 5) (.ap 8 1)))

private def cSub84 : Tree :=
  (.split 4 cSub82 cSub83 (.ap 4 3))

private def cSub85 : Tree :=
  (.split 7 (.ap 1 6) cSub79 cSub84)

private def cSub86 : Tree :=
  (.split 18 (.ap 13 5) (.split 15 (.split 17 (.ap 13 2) (.split 7 (.ap 7 8) (.ap 7 5) (.split 9
  (.ap 9 7) (.ap 1 8) (.split 11 (.ap 11 2) (.ap 11 3) (.ap 7 2)))) (.split 3 (.ap 3 10) (.split
  21 (.split 5 (.ap 5 8) (.ap 1 2) (.split 11 (.ap 11 5) (.split 7 (.ap 7 8) (.ap 3 4) (.split 4
  (.split 6 (.split 2 (.ap 2 2) (.ap 1 1) (.split 8 (.ap 4 2) (.ap 8 3) (.ap 2 3))) (.ap 6 6)
  (.ap 5 1)) (.ap 4 7) (.ap 4 3))) (.ap 5 6))) (.ap 3 9) (.ap 17 2)) (.ap 3 7))) (.ap 12 3)
  (.split 6 (.split 11 (.ap 6 5) (.split 17 (.split 20 (.ap 6 7) (.split 21 (.ap 13 4) (.ap 1
  10) (.split 9 (.ap 9 7) (.split 5 (.split 4 (.ap 4 1) (.ap 4 8) (.split 7 (.ap 5 1) (.ap 7 2)
  (.ap 4 3))) (.ap 1 4) (.ap 5 5)) (.ap 9 6))) (.ap 10 5)) (.ap 11 3) (.ap 15 2)) (.ap 11 4))
  (.ap 6 6) (.split 24 (.split 2 (.ap 2 11) (.split 3 (.ap 3 10) (.ap 1 1) (.split 0 (.split 8
  (.ap 8 8) (.ap 2 6) (.ap 6 2)) (.ap 0 1) (.ap 0 3))) (.ap 2 4)) (.ap 12 6) (.ap 6 9))))
  (.split 17 (.split 20 (.ap 17 3) (.split 26 (.split 8 (.ap 8 9) (.ap 8 6) (.split 6 (.ap 6 10)
  (.split 0 (.ap 0 13) (.ap 0 6) (.split 4 (.split 9 (.ap 9 7) (.ap 6 3) (.ap 0 9)) (.ap 4 8)
  (.ap 0 4))) (.ap 6 2))) (.ap 14 6) (.ap 10 8)) (.ap 18 1)) (.split 9 (.ap 9 7) (.ap 1 8)
  (.split 11 (.split 20 (.split 2 (.ap 2 9) (.split 0 (.split 3 (.ap 3 10) (.ap 1 1) (.split 6
  (.ap 6 7) (.split 8 (.ap 0 8) (.ap 2 6) (.ap 8 1)) (.ap 3 3))) (.ap 0 1) (.ap 0 9)) (.ap 2 8))
  (.ap 14 3) (.ap 18 1)) (.ap 11 3) (.ap 9 1))) (.ap 17 1)))

private def cSub87 : Tree :=
  (.split 11 (.ap 11 5) (.split 17 (.ap 13 4) (.ap 11 3) (.split 8 (.split 3 (.ap 3 5) (.split 5
  (.ap 5 8) (.ap 1 2) (.split 0 (.ap 0 8) (.split 18 (.ap 8 5) (.split 15 (.split 9 (.ap 9 6)
  (.ap 0 9) (.split 7 (.split 6 (.ap 6 1) (.ap 6 6) (.split 2 (.split 4 (.split 22 (.ap 4 9)
  (.ap 0 11) (.split 24 (.ap 2 11) (.ap 0 12) (.ap 10 7))) (.ap 4 7) (.ap 4 1)) (.ap 1 1) (.ap 2
  4))) (.ap 0 7) (.ap 5 2))) (.ap 12 3) (.ap 5 5)) (.ap 17 1)) (.ap 0 5))) (.ap 3 7)) (.ap 8 3)
  (.split 6 (.split 20 (.ap 6 7) (.split 26 (.ap 6 10) (.ap 14 6) (.ap 8 9)) (.ap 17 3)) (.ap 1
  5) (.ap 6 2)))) (.split 17 (.ap 13 4) (.split 9 (.split 15 (.ap 9 6) (.split 26 (.ap 16 5)
  (.split 2 (.ap 2 7) (.ap 2 12) (.split 18 (.split 8 (.ap 8 5) (.ap 8 9) (.split 5 (.ap 5 8)
  (.split 3 (.split 6 (.ap 3 3) (.split 0 (.ap 0 9) (.ap 0 6) (.split 4 (.split 20 (.ap 16 2)
  (.ap 14 6) (.ap 0 10)) (.ap 4 11) (.ap 0 4))) (.ap 2 4)) (.ap 1 2) (.ap 3 8)) (.ap 5 3))) (.ap
  12 3) (.ap 2 8))) (.split 18 (.split 8 (.ap 8 5) (.ap 1 7) (.split 5 (.ap 5 8) (.split 3
  (.split 6 (.ap 3 3) (.split 0 (.ap 0 9) (.ap 0 6) (.split 4 (.split 20 (.ap 16 2) (.ap 14 3)
  (.ap 0 10)) (.ap 4 1) (.ap 0 4))) (.ap 6 2)) (.ap 1 2) (.ap 3 8)) (.ap 5 3))) (.ap 12 3) (.ap
  10 8))) (.ap 15 4)) (.ap 1 8) (.ap 9 1)) (.ap 11 6)))

private def cSub88 : Tree :=
  (.split 11 (.split 15 (.ap 11 2) (.split 9 (.ap 9 2) (.ap 9 6) (.split 8 (.split 3 (.ap 3 5)
  (.ap 3 9) (.split 6 (.ap 6 5) (.split 0 (.ap 0 8) (.ap 0 6) (.split 5 (.ap 5 3) (.split 18
  (.ap 8 5) (.ap 6 6) (.ap 0 9)) (.ap 0 5))) (.ap 3 3))) (.ap 1 7) (.ap 8 1))) (.ap 15 4)) (.ap
  1 10) (.split 3 (.split 9 (.split 15 (.ap 3 6) (.split 8 (.ap 3 5) (.ap 1 7) (.split 5 (.ap 5
  4) (.split 6 (.ap 3 3) (.split 17 (.ap 9 4) (.split 24 (.split 20 (.ap 16 4) (.ap 14 3)
  (.split 0 (.split 2 (.ap 2 11) (.split 18 (.ap 0 9) (.ap 6 6) (.ap 18 1)) (.ap 2 9)) (.ap 0 6)
  (.ap 0 10))) (.ap 6 9) (.split 22 (.split 4 (.ap 4 9) (.ap 4 1) (.split 0 (.split 7 (.split 18
  (.ap 0 9) (.ap 6 6) (.ap 4 7)) (.ap 7 7) (.ap 4 3)) (.ap 0 6) (.ap 0 4))) (.ap 6 8) (.ap 22
  1))) (.ap 11 6)) (.ap 6 2)) (.ap 5 3))) (.ap 15 4)) (.split 15 (.split 17 (.ap 13 2) (.ap 1 8)
  (.ap 11 6)) (.ap 9 6) (.ap 15 4)) (.ap 9 1)) (.ap 3 9) (.ap 3 8)))

private def cSub89 : Tree :=
  (.split 21 cSub87 cSub88 (.ap 19 2))

private def cSub90 : Tree :=
  (.split 23 cSub86 (.ap 1 11) cSub89)

private def cSub91 : Tree :=
  (.split 1 cSub85 cSub90 (.ap 1 9))

private def cSub92 : Tree :=
  (.split 19 (.ap 13 3) cSub78 cSub91)

private def cSub93 : Tree :=
  (.split 22 (.ap 4 9) (.split 2 (.split 6 (.ap 2 2) (.ap 6 8) (.split 11 (.split 18 (.ap 4 7)
  (.ap 14 4) (.split 17 (.split 20 (.ap 2 9) (.split 8 (.split 21 (.ap 13 4) (.ap 20 1) (.split
  15 (.ap 13 2) (.split 9 (.ap 9 4) (.ap 9 3) (.split 0 (.ap 0 4) (.split 3 (.ap 3 5) (.split 23
  (.ap 11 6) (.split 5 (.ap 5 6) (.ap 5 9) (.split 1 (.split 7 (.ap 1 6) (.ap 7 8) (.ap 5 2))
  (.ap 1 11) (.ap 1 4))) (.ap 9 7)) (.ap 3 3)) (.ap 0 9))) (.ap 15 3))) (.ap 8 6) (.ap 6 2))
  (.ap 16 2)) (.ap 12 5) (.ap 16 1))) (.split 0 (.ap 0 2) (.ap 0 11) (.split 3 (.ap 2 1) (.split
  8 (.split 5 (.ap 2 3) (.split 18 (.ap 8 5) (.ap 14 4) (.split 17 (.split 9 (.ap 9 4) (.split
  15 (.ap 13 2) (.ap 3 6) (.split 21 (.ap 13 4) (.ap 3 9) (.ap 15 3))) (.ap 0 9)) (.ap 5 6) (.ap
  16 1))) (.ap 0 5)) (.ap 8 3) (.ap 0 8)) (.ap 0 3))) (.ap 6 5))) (.ap 2 10) (.split 6 (.split
  18 (.split 20 (.ap 6 7) (.split 8 (.ap 8 5) (.ap 8 6) (.split 5 (.ap 4 1) (.split 23 (.ap 13
  5) (.ap 5 9) (.split 24 (.split 21 (.ap 18 3) (.ap 20 1) (.split 11 (.ap 4 7) (.split 0
  (.split 9 (.ap 0 9) (.split 15 (.ap 6 9) (.ap 9 3) (.split 1 (.split 7 (.ap 1 6) (.ap 7 2)
  (.ap 7 8)) (.ap 1 4) (.ap 1 7))) (.ap 9 7)) (.ap 0 11) (.ap 0 8)) (.ap 11 5))) (.ap 20 2) (.ap
  8 8))) (.ap 2 3))) (.split 11 (.ap 4 7) (.split 0 (.split 8 (.ap 8 5) (.ap 8 3) (.split 5 (.ap
  4 1) (.split 9 (.ap 0 9) (.split 15 (.split 17 (.ap 13 2) (.ap 5 6) (.split 3 (.ap 0 3)
  (.split 21 (.ap 15 3) (.ap 3 9) (.split 19 (.split 7 (.ap 7 6) (.ap 3 4) (.split 23 (.ap 13 5)
  (.ap 5 9) (.ap 17 3))) (.ap 3 8) (.ap 17 2))) (.ap 3 7))) (.ap 9 3) (.ap 10 5)) (.ap 2 7))
  (.ap 2 3))) (.ap 0 11) (.ap 0 10)) (.ap 2 9))) (.ap 14 4) (.ap 2 8)) (.ap 6 8) (.ap 2 4)))
  (.ap 10 6))

private def cSub94 : Tree :=
  (.split 9 (.split 17 (.ap 9 4) (.split 11 (.ap 9 2) (.ap 11 3) (.split 22 (.split 24 (.split
  20 (.ap 20 2) (.ap 4 8) (.split 2 (.ap 2 11) (.split 0 (.split 6 (.split 3 (.ap 3 3) (.ap 2 1)
  (.split 7 (.split 8 (.ap 7 1) (.ap 2 6) (.split 5 (.ap 5 4) (.split 15 (.ap 6 9) (.split 18
  (.ap 0 9) (.ap 12 3) (.ap 16 2)) (.ap 10 5)) (.ap 5 3))) (.ap 7 5) (.ap 3 4))) (.ap 2 2) (.ap
  6 5)) (.ap 0 2) (.ap 0 10)) (.ap 2 9))) (.ap 4 10) (.split 8 (.split 7 (.ap 7 1) (.ap 7 5)
  (.split 3 (.ap 3 5) (.split 5 (.ap 5 4) (.ap 3 1) (.split 15 (.ap 8 7) (.split 18 (.ap 8 5)
  (.ap 12 3) (.split 2 (.split 20 (.split 6 (.ap 6 7) (.split 0 (.split 21 (.ap 20 1) (.ap 3 9)
  (.ap 11 5)) (.ap 0 6) (.ap 0 5)) (.ap 6 5)) (.ap 4 8) (.ap 16 4)) (.ap 2 1) (.ap 2 8))) (.ap 5
  5))) (.ap 3 4))) (.ap 4 4) (.ap 8 8))) (.ap 12 5) (.ap 10 6))) (.split 24 (.split 5 (.ap 5 4)
  (.split 3 (.split 6 (.ap 3 3) (.ap 4 1) (.split 2 (.ap 2 11) (.split 8 (.ap 3 5) (.ap 2 6)
  (.ap 6 2)) (.ap 2 4))) (.ap 3 1) (.ap 3 7)) (.split 11 (.ap 9 2) (.split 18 (.split 0 (.ap 0
  9) (.split 2 (.ap 2 11) (.ap 0 2) (.split 6 (.split 3 (.ap 3 3) (.split 8 (.ap 8 5) (.ap 4 4)
  (.ap 2 3)) (.ap 3 7)) (.ap 0 6) (.ap 2 4))) (.ap 0 5)) (.ap 4 7) (.ap 16 1)) (.ap 5 6))) (.ap
  4 10) (.ap 10 7))) (.ap 4 5) (.split 8 (.split 2 (.split 24 (.ap 2 11) (.ap 4 10) (.split 20
  (.split 11 (.ap 2 9) (.split 17 (.split 18 (.ap 8 5) (.ap 4 7) (.split 21 (.ap 13 4) (.split 3
  (.ap 3 5) (.ap 3 9) (.split 6 (.ap 6 7) (.split 0 (.split 1 (.ap 0 1) (.ap 1 10) (.split 5
  (.ap 2 3) (.ap 4 1) (.ap 1 4))) (.ap 0 6) (.ap 0 9)) (.ap 3 3))) (.ap 18 3))) (.ap 11 3) (.ap
  10 7)) (.ap 9 1)) (.ap 4 8) (.ap 16 4))) (.split 3 (.ap 3 5) (.ap 2 1) (.split 6 (.split 7
  (.ap 6 1) (.ap 2 5) (.split 20 (.ap 6 7) (.ap 4 8) (.split 0 (.split 18 (.ap 8 5) (.split 11
  (.split 5 (.ap 5 3) (.split 15 (.ap 11 2) (.ap 12 3) (.ap 3 6)) (.ap 5 2)) (.ap 4 7) (.ap 3
  4)) (.ap 16 2)) (.ap 0 2) (.ap 0 10)))) (.ap 2 2) (.ap 3 3))) (.ap 2 7)) (.ap 4 4) (.ap 8 1)))

private def cSub95 : Tree :=
  (.split 4 cSub93 cSub94 (.ap 4 6))

private def cSub96 : Tree :=
  (.split 16 cSub92 (.ap 12 2) cSub95)

private def cSub97 : Tree :=
  (.split 6 (.split 24 (.split 15 (.ap 6 9) (.ap 12 3) (.split 16 (.ap 8 8) (.split 20 (.ap 6 7)
  (.ap 12 4) (.split 10 (.ap 6 2) (.split 2 (.ap 2 11) (.ap 2 8) (.split 4 (.ap 4 2) (.ap 4 6)
  (.split 3 (.ap 3 5) (.split 11 (.split 9 (.ap 9 2) (.split 0 (.split 17 (.split 21 (.ap 13 4)
  (.ap 3 9) (.split 7 (.ap 6 1) (.split 5 (.ap 5 6) (.ap 5 2) (.split 22 (.ap 0 11) (.ap 10 6)
  (.ap 20 1))) (.ap 7 7))) (.ap 3 7) (.ap 14 3)) (.ap 0 9) (.ap 0 2)) (.ap 4 5)) (.ap 10 1) (.ap
  2 9)) (.ap 2 1)))) (.ap 10 5))) (.ap 14 1))) (.ap 12 6) (.split 4 (.ap 4 2) (.split 20 (.ap 6
  7) (.ap 4 8) (.split 16 (.split 11 (.ap 6 5) (.ap 4 7) (.split 19 (.ap 13 3) (.split 17
  (.split 15 (.ap 13 2) (.ap 12 3) (.split 7 (.ap 6 1) (.split 2 (.split 5 (.ap 2 3) (.ap 5 7)
  (.split 10 (.ap 2 4) (.ap 4 3) (.ap 10 5))) (.ap 2 5) (.ap 2 9)) (.ap 7 4))) (.ap 17 1) (.ap
  14 3)) (.ap 14 5))) (.split 10 (.ap 6 2) (.ap 4 6) (.split 15 (.split 11 (.ap 11 2) (.ap 4 7)
  (.split 17 (.ap 13 2) (.ap 16 1) (.ap 10 7))) (.ap 12 3) (.ap 10 5))) (.ap 16 4))) (.ap 4
  10))) (.ap 6 6) (.split 15 (.split 22 (.ap 8 7) (.split 17 (.ap 13 2) (.ap 12 5) (.split 11
  (.ap 11 2) (.split 10 (.split 20 (.ap 10 5) (.ap 18 2) (.ap 14 3)) (.ap 10 1) (.ap 6 4)) (.ap
  11 3))) (.ap 6 8)) (.ap 12 3) (.split 24 (.split 16 (.ap 8 8) (.split 10 (.split 17 (.ap 10 7)
  (.ap 16 1) (.split 20 (.split 22 (.ap 20 2) (.split 2 (.ap 2 11) (.ap 2 10) (.split 19 (.split
  26 (.split 3 (.ap 3 5) (.split 21 (.ap 19 1) (.ap 3 9) (.split 7 (.ap 7 6) (.split 9 (.ap 8 1)
  (.split 0 (.ap 0 13) (.ap 0 9) (.split 1 (.ap 1 9) (.split 4 (.split 11 (.split 5 (.ap 5 3)
  (.ap 1 4) (.split 23 (.ap 20 3) (.ap 1 11) (.ap 5 9))) (.ap 3 4) (.ap 11 3)) (.ap 1 3) (.ap 2
  2)) (.ap 0 1))) (.ap 9 6)) (.ap 7 7))) (.split 0 (.ap 0 13) (.split 1 (.ap 1 9) (.split 9 (.ap
  8 1) (.ap 0 9) (.ap 3 6)) (.ap 1 1)) (.ap 0 3))) (.ap 18 4) (.ap 2 12)) (.ap 16 3) (.ap 15
  2))) (.ap 6 8)) (.ap 12 4) (.ap 14 3))) (.split 2 (.ap 2 11) (.ap 2 8) (.split 4 (.split 22
  (.ap 4 9) (.ap 10 6) (.ap 6 8)) (.ap 4 6) (.ap 2 2))) (.ap 6 4)) (.ap 14 1)) (.ap 12 6) (.ap 6
  9))))

private def cSub98 : Tree :=
  (.split 16 (.ap 10 6) (.split 9 (.ap 8 1) (.split 6 (.ap 6 2) (.ap 6 3) (.split 15 (.ap 8 7)
  (.ap 9 3) (.split 23 (.split 21 (.ap 21 1) (.split 3 (.ap 3 10) (.ap 3 9) (.split 24 (.ap 22
  1) (.split 0 (.split 11 (.ap 0 11) (.ap 11 5) (.split 4 (.ap 4 9) (.split 7 (.ap 7 3) (.split
  1 (.split 2 (.ap 0 1) (.ap 2 7) (.split 5 (.ap 0 5) (.ap 5 2) (.split 17 (.split 19 (.ap 1 9)
  (.split 20 (.ap 0 10) (.ap 4 8) (.ap 2 9)) (.ap 3 8)) (.ap 7 5) (.ap 5 6)))) (.ap 1 3) (.ap 1
  5)) (.ap 7 4)) (.ap 4 7))) (.ap 0 12) (.ap 0 3)) (.ap 6 9))) (.ap 15 3)) (.ap 9 7) (.split 7
  (.ap 7 3) (.split 5 (.split 2 (.ap 2 3) (.ap 2 7) (.split 4 (.ap 4 9) (.split 11 (.ap 5 3)
  (.ap 7 2) (.split 1 (.split 17 (.split 19 (.ap 1 9) (.split 20 (.split 21 (.ap 5 8) (.split 3
  (.ap 3 7) (.ap 3 9) (.split 0 (.ap 0 10) (.split 24 (.ap 10 7) (.ap 0 12) (.ap 6 9)) (.ap 0
  3))) (.ap 15 3)) (.ap 4 8) (.ap 2 9)) (.ap 15 4)) (.ap 7 5) (.ap 11 6)) (.ap 1 3) (.ap 1 5)))
  (.ap 2 2))) (.ap 5 2) (.ap 5 9)) (.ap 7 8))))) (.split 4 (.ap 4 9) (.split 0 (.split 20 (.ap 0
  10) (.ap 4 8) (.split 26 (.ap 0 13) (.split 6 (.ap 6 2) (.ap 6 10) (.split 3 (.ap 3 5) (.split
  5 (.ap 0 5) (.ap 3 1) (.split 7 (.ap 7 3) (.split 1 (.split 2 (.ap 0 1) (.ap 2 5) (.split 11
  (.ap 0 11) (.ap 3 4) (.ap 2 9))) (.ap 1 3) (.ap 1 4)) (.ap 5 2))) (.ap 3 3))) (.ap 14 6)))
  (.split 6 (.ap 6 2) (.ap 0 6) (.split 3 (.ap 3 5) (.split 21 (.split 5 (.ap 5 8) (.ap 3 1)
  (.split 7 (.ap 7 3) (.split 1 (.split 11 (.ap 1 10) (.ap 3 4) (.split 17 (.ap 13 4) (.ap 7 5)
  (.ap 5 6))) (.ap 1 3) (.ap 1 4)) (.ap 5 2))) (.ap 3 9) (.split 7 (.ap 7 3) (.split 15 (.ap 8
  7) (.split 24 (.split 2 (.ap 2 11) (.ap 2 5) (.split 17 (.ap 10 7) (.ap 7 5) (.split 1 (.split
  11 (.split 5 (.ap 5 3) (.ap 3 2) (.split 19 (.ap 1 9) (.split 20 (.ap 20 2) (.ap 4 8) (.ap 14
  3)) (.ap 9 5))) (.ap 7 4) (.ap 11 3)) (.ap 1 3) (.ap 1 8)))) (.ap 0 12) (.ap 18 3)) (.ap 9 6))
  (.ap 7 7))) (.ap 3 3))) (.ap 0 9)) (.ap 4 5))) (.ap 14 2))

private def cSub99 : Tree :=
  (.split 4 (.ap 4 9) (.split 16 (.split 0 (.ap 0 8) (.split 24 (.ap 8 8) (.ap 0 12) (.split 19
  (.ap 16 3) (.split 20 (.split 6 (.ap 6 7) (.ap 0 6) (.split 15 (.ap 8 7) (.split 21 (.ap 20 1)
  (.split 3 (.ap 3 5) (.ap 3 9) (.split 9 (.split 2 (.ap 2 7) (.ap 0 2) (.split 1 (.split 5 (.ap
  5 4) (.ap 5 7) (.split 7 (.ap 1 6) (.ap 4 3) (.ap 3 2))) (.ap 1 9) (.ap 1 1))) (.ap 9 6) (.ap
  3 3))) (.ap 18 3)) (.ap 6 9))) (.ap 0 10) (.split 26 (.split 6 (.ap 6 10) (.ap 0 6) (.split 15
  (.ap 8 7) (.split 17 (.ap 8 9) (.ap 15 2) (.ap 14 3)) (.ap 6 9))) (.ap 12 7) (.ap 14 6))) (.ap
  14 5))) (.split 7 (.split 9 (.ap 7 1) (.split 6 (.ap 6 1) (.ap 6 3) (.split 3 (.ap 3 5)
  (.split 15 (.ap 8 7) (.ap 3 6) (.split 21 (.split 5 (.ap 5 8) (.ap 3 1) (.split 11 (.ap 11 5)
  (.ap 10 1) (.split 1 (.ap 1 6) (.split 17 (.ap 13 4) (.ap 1 8) (.ap 5 6)) (.ap 1 5)))) (.ap 3
  9) (.ap 15 3))) (.ap 0 3))) (.ap 0 9)) (.ap 4 3) (.ap 0 7))) (.ap 4 6) (.ap 14 2)) (.split 11
  (.split 9 (.ap 9 2) (.split 15 (.ap 8 7) (.ap 9 3) (.split 3 (.ap 3 5) (.split 21 (.split 16
  (.ap 11 5) (.split 17 (.ap 13 4) (.ap 3 7) (.split 20 (.ap 20 1) (.ap 12 4) (.ap 14 3))) (.ap
  14 2)) (.ap 3 9) (.ap 15 3)) (.split 5 (.ap 5 3) (.split 0 (.ap 0 11) (.ap 0 5) (.split 6
  (.split 1 (.ap 1 5) (.ap 1 4) (.split 7 (.ap 6 1) (.ap 5 2) (.ap 0 7))) (.ap 6 3) (.ap 0 3)))
  (.ap 3 1)))) (.ap 4 5)) (.ap 10 1) (.ap 4 7)))

private def cSub100 : Tree :=
  (.split 10 cSub98 cSub99 (.ap 10 4))

private def cSub101 : Tree :=
  (.split 16 (.ap 10 3) (.split 9 (.ap 8 1) (.split 6 (.ap 6 2) (.ap 6 3) (.split 17 (.split 15
  (.ap 13 2) (.ap 9 3) (.split 21 (.ap 13 4) (.split 3 (.ap 3 7) (.ap 3 9) (.split 24 (.ap 10 7)
  (.split 0 (.split 20 (.ap 0 10) (.ap 16 4) (.split 19 (.split 25 (.ap 13 6) (.split 7 (.ap 7
  6) (.ap 7 9) (.split 5 (.ap 0 5) (.split 1 (.ap 1 9) (.ap 1 4) (.split 2 (.split 4 (.ap 0 4)
  (.split 11 (.split 23 (.ap 11 6) (.ap 9 7) (.ap 7 8)) (.ap 11 5) (.ap 1 5)) (.ap 1 3)) (.ap 2
  10) (.ap 1 1))) (.ap 3 2))) (.ap 3 11)) (.ap 16 3) (.ap 18 1))) (.ap 0 12) (.ap 0 3)) (.ap 6
  9))) (.ap 15 3))) (.ap 12 5) (.split 19 (.split 20 (.split 15 (.ap 10 5) (.ap 9 3) (.split 21
  (.ap 19 1) (.split 3 (.ap 3 5) (.ap 3 9) (.split 0 (.ap 0 10) (.split 11 (.split 2 (.ap 2 9)
  (.ap 2 10) (.split 1 (.ap 1 9) (.split 5 (.ap 5 3) (.ap 1 4) (.split 7 (.ap 7 6) (.split 4
  (.split 23 (.split 24 (.split 25 (.ap 13 6) (.ap 7 9) (.ap 3 11)) (.ap 0 12) (.ap 6 9)) (.ap 1
  11) (.ap 5 9)) (.ap 1 3) (.ap 2 2)) (.ap 3 2))) (.ap 1 1))) (.ap 0 11) (.ap 11 3)) (.ap 0 3)))
  (.ap 15 3))) (.ap 12 4) (.ap 14 3)) (.ap 16 3) (.ap 17 1)))) (.split 19 (.split 20 (.split 0
  (.ap 0 10) (.split 6 (.ap 6 7) (.ap 0 6) (.split 3 (.ap 3 5) (.split 21 (.ap 19 1) (.ap 3 9)
  (.split 7 (.ap 7 6) (.split 15 (.ap 10 5) (.split 24 (.split 2 (.ap 2 11) (.ap 2 10) (.split
  17 (.ap 10 7) (.ap 12 5) (.split 1 (.ap 1 9) (.split 4 (.split 11 (.split 5 (.ap 5 3) (.ap 3
  2) (.split 23 (.split 25 (.ap 13 6) (.ap 7 9) (.ap 9 8)) (.ap 1 11) (.ap 5 9))) (.ap 0 11)
  (.ap 11 3)) (.ap 1 3) (.ap 4 5)) (.ap 1 8)))) (.ap 0 12) (.ap 18 3)) (.ap 9 6)) (.ap 7 7)))
  (.ap 3 3))) (.ap 0 9)) (.ap 12 4) (.split 17 (.split 26 (.ap 8 9) (.split 6 (.ap 6 2) (.ap 6
  10) (.split 3 (.ap 3 7) (.split 21 (.ap 13 4) (.ap 3 9) (.split 7 (.ap 7 6) (.split 15 (.ap 15
  2) (.split 4 (.split 0 (.ap 0 4) (.split 24 (.ap 10 7) (.ap 0 12) (.ap 18 3)) (.ap 0 9)) (.ap
  4 11) (.ap 4 5)) (.ap 9 6)) (.ap 7 7))) (.ap 3 3))) (.ap 14 6)) (.ap 12 5) (.ap 14 3))) (.ap
  16 3) (.ap 9 5))) (.ap 14 2))

private def cSub102 : Tree :=
  (.split 16 (.split 24 (.ap 8 8) (.split 0 (.ap 0 8) (.ap 0 12) (.split 17 (.split 9 (.ap 9 4)
  (.split 15 (.ap 13 2) (.ap 9 3) (.split 21 (.ap 13 4) (.split 3 (.ap 3 5) (.ap 3 9) (.split 6
  (.split 7 (.ap 6 1) (.split 4 (.ap 4 2) (.ap 4 3) (.split 2 (.split 5 (.ap 2 3) (.ap 5 2) (.ap
  3 1)) (.ap 2 10) (.ap 0 2))) (.ap 0 7)) (.ap 6 3) (.ap 0 3))) (.ap 15 3))) (.ap 0 9)) (.ap 10
  7) (.split 11 (.split 9 (.ap 9 2) (.split 6 (.ap 6 5) (.ap 6 3) (.split 3 (.ap 3 5) (.split 15
  (.ap 11 2) (.ap 3 6) (.split 19 (.ap 13 3) (.split 5 (.ap 5 3) (.ap 5 7) (.split 20 (.split 2
  (.ap 2 9) (.ap 2 10) (.split 1 (.split 7 (.ap 1 6) (.split 4 (.split 21 (.ap 1 10) (.ap 3 9)
  (.ap 15 3)) (.ap 4 3) (.ap 2 2)) (.ap 0 7)) (.ap 1 9) (.ap 0 1))) (.ap 20 2) (.ap 14 3))) (.ap
  15 2))) (.ap 0 3))) (.ap 0 9)) (.ap 10 1) (.ap 11 3)))) (.split 19 (.ap 13 3) (.split 21
  (.split 5 (.ap 5 8) (.ap 5 7) (.split 11 (.ap 11 5) (.ap 10 1) (.split 17 (.ap 13 4) (.ap 12
  5) (.ap 5 6)))) (.split 3 (.ap 3 5) (.ap 3 9) (.split 25 (.split 1 (.ap 1 12) (.ap 1 9)
  (.split 2 (.split 5 (.ap 2 3) (.ap 5 7) (.ap 1 2)) (.ap 2 10) (.ap 1 1))) (.ap 19 3) (.ap 3
  11))) (.ap 18 3)) (.ap 14 5))) (.ap 10 6) (.ap 14 2))

private def cSub103 : Tree :=
  (.split 10 cSub101 cSub102 (.ap 10 4))

private def cSub104 : Tree :=
  (.split 22 cSub100 cSub103 (.ap 14 4))

private def cSub105 : Tree :=
  (.split 18 (.ap 8 5) cSub97 cSub104)

private def cSub106 : Tree :=
  (.split 17 (.ap 13 2) (.split 7 (.ap 7 3) (.ap 7 5) (.split 21 (.split 18 (.ap 15 3) (.split 6
  (.split 24 (.ap 6 9) (.ap 12 6) (.split 4 (.split 19 (.split 20 (.ap 6 7) (.split 22 (.ap 4 9)
  (.ap 12 5) (.split 23 (.ap 15 4) (.ap 17 3) (.ap 22 1))) (.ap 16 4)) (.ap 17 1) (.ap 14 5))
  (.ap 4 4) (.ap 4 10))) (.ap 6 6) (.split 5 (.ap 5 8) (.split 11 (.ap 11 2) (.ap 5 6) (.ap 6
  5)) (.ap 5 1))) (.ap 14 2)) (.split 25 (.split 19 (.ap 13 6) (.ap 17 2) (.split 22 (.split 4
  (.ap 4 9) (.ap 4 4) (.split 1 (.ap 1 12) (.split 9 (.split 3 (.ap 3 6) (.ap 3 9) (.split 5
  (.ap 5 10) (.split 2 (.split 11 (.ap 11 2) (.ap 1 10) (.ap 3 8)) (.ap 2 3) (.ap 2 1)) (.ap 3
  2))) (.ap 1 8) (.ap 9 5)) (.ap 1 3))) (.ap 12 5) (.ap 16 3))) (.ap 17 4) (.ap 7 9)) (.ap 7
  7))) (.split 11 (.ap 11 2) (.split 5 (.ap 5 5) (.ap 5 3) (.split 20 (.ap 10 5) (.split 18
  (.split 2 (.ap 2 8) (.ap 2 9) (.split 23 (.ap 13 5) (.split 26 (.ap 10 8) (.ap 20 3) (.ap 2
  12)) (.ap 5 9))) (.split 25 (.split 19 (.ap 13 6) (.ap 18 1) (.split 22 (.split 4 (.ap 4 9)
  (.ap 4 8) (.split 6 (.split 2 (.ap 2 4) (.ap 2 9) (.split 24 (.ap 6 9) (.ap 12 6) (.ap 4 10)))
  (.ap 6 6) (.ap 4 1))) (.ap 18 2) (.ap 16 3))) (.ap 11 7) (.split 7 (.ap 7 3) (.split 3 (.split
  9 (.ap 3 6) (.ap 7 2) (.ap 9 8)) (.ap 3 4) (.ap 3 11)) (.ap 7 9))) (.ap 14 2)) (.ap 14 3)))
  (.ap 11 3)))

private def cSub107 : Tree :=
  (.split 18 (.split 23 (.ap 13 5) (.split 7 (.ap 7 3) (.ap 7 8) (.split 25 (.split 1 (.ap 1 12)
  (.ap 1 11) (.split 4 (.split 19 (.ap 13 6) (.ap 15 4) (.split 9 (.split 0 (.ap 0 9) (.split 22
  (.ap 4 9) (.ap 8 7) (.ap 16 3)) (.ap 0 7)) (.ap 9 3) (.ap 9 5))) (.ap 4 4) (.ap 1 3))) (.split
  21 (.split 5 (.ap 5 8) (.ap 5 10) (.split 9 (.split 0 (.ap 0 9) (.split 6 (.split 3 (.ap 3 3)
  (.split 20 (.ap 6 7) (.ap 15 5) (.split 17 (.ap 13 4) (.split 11 (.ap 9 2) (.ap 11 6) (.split
  2 (.ap 2 8) (.split 24 (.ap 18 3) (.ap 0 12) (.ap 16 4)) (.ap 2 9))) (.ap 14 3))) (.ap 3 2))
  (.ap 0 6) (.ap 5 1)) (.ap 0 7)) (.ap 9 3) (.ap 5 2))) (.ap 21 2) (.ap 7 7)) (.ap 7 9)))
  (.split 9 (.split 5 (.ap 5 4) (.split 2 (.ap 2 8) (.ap 2 3) (.split 11 (.ap 9 2) (.ap 5 3)
  (.split 17 (.ap 9 4) (.split 7 (.ap 7 3) (.ap 7 5) (.split 0 (.ap 0 9) (.split 6 (.split 3
  (.ap 3 3) (.split 20 (.ap 6 7) (.split 21 (.split 24 (.ap 18 3) (.ap 0 12) (.split 4 (.split
  19 (.split 1 (.ap 1 9) (.ap 1 7) (.split 22 (.ap 4 9) (.ap 8 7) (.ap 22 1))) (.ap 5 7) (.ap 14
  5)) (.ap 4 8) (.ap 4 10))) (.ap 3 9) (.ap 7 7)) (.ap 2 9)) (.ap 3 4)) (.ap 0 6) (.ap 6 5))
  (.ap 0 7))) (.ap 11 6)))) (.ap 5 9)) (.ap 9 3) (.ap 9 7))) (.ap 12 3) (.ap 14 2))

private def cSub108 : Tree :=
  (.split 15 cSub106 cSub107 (.ap 14 1))

private def cSub109 : Tree :=
  (.split 16 (.ap 10 3) (.ap 8 4) cSub108)

private def cSub110 : Tree :=
  (.split 26 (.ap 6 10) (.split 19 (.ap 13 3) (.ap 12 7) (.split 18 (.split 17 (.ap 16 1) (.ap 8
  9) (.split 11 (.ap 6 5) (.split 20 (.ap 6 7) (.split 23 (.ap 13 5) (.ap 20 3) (.split 5
  (.split 4 (.ap 4 1) (.ap 4 8) (.split 7 (.ap 5 1) (.split 3 (.split 1 (.ap 1 2) (.split 9 (.ap
  5 4) (.ap 7 2) (.ap 9 5)) (.ap 1 9)) (.ap 3 4) (.ap 3 7)) (.ap 4 3))) (.ap 5 3) (.ap 5 9)))
  (.ap 14 3)) (.ap 11 3))) (.split 24 (.split 15 (.ap 6 9) (.ap 12 3) (.split 11 (.ap 6 5)
  (.split 5 (.split 4 (.ap 4 1) (.ap 4 7) (.split 7 (.ap 5 1) (.split 2 (.ap 2 11) (.ap 2 5)
  (.split 3 (.split 0 (.ap 0 3) (.split 1 (.ap 1 2) (.split 9 (.ap 5 4) (.ap 0 9) (.ap 9 5))
  (.ap 1 9)) (.ap 0 2)) (.ap 3 4) (.ap 2 1))) (.ap 4 3))) (.ap 5 3) (.ap 5 5)) (.ap 11 4))) (.ap
  12 6) (.ap 14 5)) (.ap 10 4))) (.split 20 (.ap 6 7) (.split 2 (.split 4 (.ap 2 2) (.ap 4 8)
  (.split 9 (.ap 2 7) (.split 7 (.split 15 (.split 24 (.ap 2 11) (.split 18 (.split 23 (.ap 7 8)
  (.split 1 (.ap 1 6) (.ap 1 11) (.split 17 (.ap 13 2) (.ap 17 3) (.split 11 (.ap 6 5) (.split 5
  (.ap 5 1) (.ap 5 3) (.split 0 (.split 3 (.ap 0 3) (.split 19 (.ap 7 6) (.ap 3 8) (.ap 1 9))
  (.ap 3 7)) (.ap 0 12) (.ap 0 5))) (.ap 11 3)))) (.split 5 (.ap 5 1) (.split 1 (.ap 1 6) (.ap 1
  4) (.split 11 (.ap 6 5) (.ap 5 3) (.split 17 (.ap 13 2) (.split 19 (.ap 7 6) (.ap 5 7) (.ap 1
  9)) (.ap 11 6)))) (.ap 5 9))) (.ap 12 6) (.ap 10 8)) (.ap 4 10)) (.ap 9 3) (.ap 4 11)) (.ap 7
  1) (.ap 4 3)) (.ap 4 5))) (.split 11 (.ap 6 5) (.ap 2 9) (.split 18 (.split 17 (.ap 16 1)
  (.split 23 (.ap 13 5) (.ap 17 3) (.split 5 (.split 4 (.ap 4 1) (.ap 4 8) (.split 7 (.ap 5 1)
  (.ap 7 5) (.ap 4 3))) (.ap 2 3) (.ap 5 9))) (.ap 11 3)) (.split 19 (.ap 13 3) (.ap 18 1)
  (.split 15 (.split 17 (.ap 13 2) (.split 24 (.ap 6 9) (.ap 12 6) (.ap 14 5)) (.ap 11 3)) (.ap
  12 3) (.ap 11 4))) (.ap 10 8))) (.ap 2 12)) (.ap 14 6)))

private def cSub111 : Tree :=
  (.split 18 (.split 9 (.split 0 (.ap 0 9) (.ap 0 6) (.split 5 (.ap 5 4) (.split 2 (.ap 2 7)
  (.ap 2 3) (.split 4 (.split 7 (.split 1 (.ap 1 6) (.split 11 (.ap 4 7) (.ap 1 5) (.split 17
  (.ap 9 4) (.split 19 (.ap 7 6) (.ap 5 7) (.split 3 (.split 15 (.ap 3 6) (.ap 1 7) (.ap 11 4))
  (.ap 1 2) (.ap 3 8))) (.ap 11 3))) (.ap 0 1)) (.ap 6 1) (.ap 0 7)) (.ap 4 4) (.ap 0 2))) (.ap
  0 5))) (.ap 6 3) (.split 4 (.split 11 (.ap 4 7) (.split 19 (.ap 13 3) (.split 17 (.ap 16 1)
  (.split 22 (.ap 4 9) (.ap 12 5) (.split 23 (.ap 13 5) (.ap 11 6) (.split 5 (.split 3 (.ap 3 1)
  (.ap 3 8) (.split 15 (.split 21 (.ap 5 8) (.ap 17 2) (.ap 21 1)) (.ap 11 4) (.ap 3 6))) (.ap 5
  7) (.ap 5 9)))) (.split 1 (.split 3 (.split 5 (.ap 1 2) (.ap 5 7) (.split 0 (.split 7 (.ap 1
  6) (.ap 6 1) (.ap 5 2)) (.ap 0 6) (.ap 0 5))) (.ap 3 8) (.ap 3 7)) (.ap 1 5) (.ap 1 8))) (.ap
  9 5)) (.ap 9 1)) (.ap 4 4) (.ap 4 5))) (.ap 6 6) (.ap 10 4))

private def cSub112 : Tree :=
  (.split 6 cSub110 cSub111 (.ap 6 4))

private def cSub113 : Tree :=
  (.split 4 (.split 22 (.ap 4 9) (.split 15 (.split 17 (.ap 13 2) (.ap 12 5) (.split 11 (.ap 11
  2) (.split 26 (.ap 4 11) (.split 18 (.split 24 (.split 2 (.ap 2 11) (.ap 2 10) (.split 6 (.ap
  6 9) (.split 9 (.split 0 (.ap 0 9) (.ap 0 11) (.split 1 (.split 3 (.ap 3 6) (.split 5 (.ap 5
  4) (.ap 5 3) (.ap 0 5)) (.ap 3 7)) (.ap 1 5) (.ap 0 1))) (.ap 6 3) (.ap 2 7)) (.ap 6 4))) (.ap
  22 2) (.ap 10 7)) (.ap 18 4) (.ap 10 4)) (.split 2 (.split 0 (.ap 0 2) (.ap 0 11) (.split 3
  (.ap 2 1) (.split 5 (.split 6 (.ap 2 2) (.split 7 (.split 1 (.ap 1 6) (.ap 1 5) (.split 9 (.ap
  5 4) (.ap 6 3) (.ap 1 8))) (.ap 3 4) (.ap 0 7)) (.ap 6 10)) (.ap 5 3) (.ap 0 5)) (.ap 3 7)))
  (.ap 2 10) (.ap 2 12))) (.ap 11 3))) (.ap 8 7) (.ap 14 1)) (.ap 10 6)) (.ap 4 4) (.ap 4 6))

private def cSub114 : Tree :=
  (.split 16 cSub112 (.ap 8 4) cSub113)

private def cSub115 : Tree :=
  (.split 10 cSub109 (.ap 8 2) cSub114)

private def cSub116 : Tree :=
  (.split 20 (.split 11 (.ap 2 9) (.split 10 (.split 24 (.ap 2 11) (.split 0 (.ap 0 10) (.ap 0
  12) (.split 7 (.ap 7 3) (.split 15 (.ap 10 5) (.ap 7 4) (.split 16 (.ap 10 3) (.split 6 (.ap 6
  7) (.ap 6 5) (.split 3 (.split 1 (.ap 1 1) (.split 4 (.ap 2 1) (.ap 1 3) (.ap 0 4)) (.ap 1 7))
  (.ap 3 4) (.ap 0 3))) (.ap 0 8))) (.ap 0 7))) (.split 16 (.ap 10 3) (.split 6 (.ap 6 7) (.ap 6
  5) (.split 7 (.ap 7 3) (.split 15 (.ap 10 5) (.ap 7 4) (.ap 6 9)) (.ap 6 1))) (.ap 8 8))) (.ap
  10 1) (.split 6 (.ap 6 7) (.split 9 (.split 16 (.ap 2 7) (.ap 6 5) (.split 0 (.split 1 (.ap 0
  1) (.ap 1 5) (.split 4 (.ap 0 2) (.split 5 (.ap 5 4) (.ap 4 1) (.split 18 (.ap 0 9) (.ap 4 7)
  (.ap 10 4))) (.ap 4 6))) (.ap 0 6) (.ap 0 8))) (.ap 6 3) (.ap 8 1)) (.ap 6 4))) (.ap 8 3))
  (.split 4 (.split 6 (.ap 2 2) (.split 0 (.ap 0 2) (.ap 0 6) (.split 16 (.split 9 (.ap 2 7)
  (.ap 6 3) (.split 10 (.ap 4 6) (.split 11 (.split 15 (.ap 11 2) (.ap 10 5) (.split 3 (.ap 2 1)
  (.split 18 (.ap 4 7) (.ap 6 6) (.ap 0 9)) (.ap 3 6))) (.ap 10 1) (.ap 8 3)) (.ap 8 1))) (.ap
  12 4) (.ap 0 8))) (.split 22 (.ap 4 9) (.split 24 (.ap 2 11) (.ap 20 2) (.split 16 (.split 10
  (.ap 4 6) (.split 0 (.ap 0 2) (.ap 0 10) (.split 3 (.ap 2 1) (.split 11 (.split 15 (.ap 11 2)
  (.ap 10 5) (.ap 6 9)) (.ap 10 1) (.ap 8 3)) (.ap 0 3))) (.ap 6 4)) (.ap 12 4) (.ap 8 8))) (.ap
  6 8))) (.ap 4 8) (.split 24 (.ap 2 11) (.split 0 (.split 16 (.split 9 (.ap 2 7) (.split 6
  (.split 11 (.ap 6 5) (.split 10 (.ap 2 4) (.ap 10 1) (.split 7 (.split 18 (.split 19 (.ap 7 6)
  (.split 3 (.ap 0 3) (.ap 3 8) (.split 5 (.ap 5 1) (.ap 5 7) (.ap 3 1))) (.split 1 (.ap 1 6)
  (.split 5 (.ap 5 1) (.ap 1 4) (.split 3 (.ap 0 3) (.split 15 (.split 17 (.ap 13 2) (.ap 1 8)
  (.split 21 (.ap 15 3) (.ap 1 10) (.ap 17 2))) (.ap 3 6) (.ap 5 5)) (.ap 3 1))) (.ap 1 9)))
  (.ap 12 6) (.ap 10 4)) (.ap 7 2) (.ap 4 3))) (.ap 8 3)) (.ap 6 3) (.ap 4 2)) (.ap 4 5)) (.ap
  16 4) (.split 18 (.split 9 (.ap 0 9) (.split 6 (.split 10 (.ap 2 8) (.split 11 (.split 15 (.ap
  11 2) (.ap 10 5) (.ap 14 1)) (.ap 10 1) (.ap 8 3)) (.ap 4 6)) (.ap 6 3) (.ap 4 2)) (.ap 4 5))
  (.ap 12 6) (.ap 14 2))) (.ap 0 12) (.ap 0 4)) (.ap 4 10))) (.ap 8 6))

private def cSub117 : Tree :=
  (.split 7 (.split 11 (.split 15 (.ap 7 4) (.split 9 (.ap 9 2) (.ap 9 3) (.split 10 (.ap 7 3)
  (.split 19 (.ap 7 6) (.split 1 (.ap 1 6) (.ap 1 9) (.split 5 (.split 6 (.ap 5 1) (.ap 2 4)
  (.split 3 (.ap 3 4) (.split 4 (.split 17 (.ap 5 6) (.ap 3 7) (.ap 1 8)) (.ap 2 1) (.ap 4 5))
  (.ap 3 3))) (.ap 5 7) (.ap 1 4))) (.ap 9 5)) (.ap 8 1))) (.split 1 (.ap 1 6) (.split 3 (.ap 3
  4) (.ap 1 1) (.split 9 (.ap 9 2) (.split 16 (.split 6 (.ap 6 5) (.ap 6 3) (.split 0 (.split 10
  (.ap 10 3) (.split 19 (.ap 7 6) (.ap 1 9) (.split 17 (.split 5 (.ap 5 6) (.ap 1 4) (.split 18
  (.ap 16 1) (.ap 2 8) (.split 21 (.ap 11 5) (.split 22 (.ap 0 11) (.ap 2 10) (.ap 6 8)) (.ap 15
  3)))) (.ap 1 8) (.ap 15 2))) (.ap 6 4)) (.ap 0 1) (.ap 0 3))) (.ap 2 7) (.ap 14 1)) (.ap 3
  6))) (.ap 1 7))) (.split 10 (.ap 7 3) (.ap 10 1) (.split 20 (.split 6 (.ap 6 7) (.split 1 (.ap
  1 6) (.ap 1 5) (.split 9 (.split 18 (.split 0 (.ap 0 9) (.ap 0 6) (.split 4 (.split 5 (.ap 5
  4) (.split 16 (.ap 16 2) (.ap 6 5) (.ap 0 8)) (.ap 0 5)) (.ap 2 2) (.ap 0 4))) (.ap 6 6) (.ap
  10 4)) (.ap 6 3) (.ap 8 1))) (.ap 6 4)) (.ap 2 9) (.ap 8 6))) (.ap 8 3)) (.ap 2 5) (.split 9
  (.split 11 (.ap 9 2) (.split 20 (.split 6 (.ap 6 7) (.split 0 (.split 10 (.ap 0 10) (.ap 2 4)
  (.split 4 (.split 18 (.ap 0 9) (.ap 6 6) (.ap 10 4)) (.ap 2 2) (.ap 4 3))) (.ap 0 6) (.ap 0
  7)) (.ap 6 1)) (.ap 2 9) (.ap 8 6)) (.ap 8 3)) (.split 6 (.split 20 (.ap 6 7) (.split 11
  (.split 15 (.ap 11 2) (.ap 9 3) (.split 1 (.ap 1 5) (.split 0 (.split 3 (.ap 0 3) (.ap 1 1)
  (.split 5 (.split 4 (.ap 4 1) (.ap 4 8) (.split 10 (.ap 0 5) (.split 16 (.ap 6 5) (.ap 2 7)
  (.ap 14 1)) (.ap 4 3))) (.ap 1 4) (.ap 3 2))) (.ap 0 1) (.ap 0 7)) (.ap 1 7))) (.ap 2 9) (.ap
  8 3)) (.ap 8 6)) (.ap 6 3) (.ap 6 1)) (.ap 7 1)))

private def cSub118 : Tree :=
  (.split 2 cSub116 cSub117 (.ap 2 6))

private def cert33a : Tree :=
  (.split 11 (.ap 11 1) cSub37 cSub58)

private def cert33b : Tree :=
  (.split 10 cSub77 (.ap 10 2) cSub96)

private def cert33c : Tree :=
  (.split 8 cSub105 cSub115 cSub118)

private theorem checkA : cert33a.check [12, 13] [14] [] = true := by decide +kernel
private theorem checkB : cert33b.check [13] [14, 12] [] = true := by decide +kernel
private theorem checkC : cert33c.check [13] [12] [14] = true := by decide +kernel

/-- Reverse a progression in the interval from 0 to 26. -/
private theorem unreflect (c : ℕ → Fin 3) (h : HasMonoAP 3 3 27 (fun p => c (26 - p))) :
    HasMonoAP 3 3 27 c := by
  obtain ⟨a, d, hd, hn, hm⟩ := h
  change a + 2 * d < 27 at hn
  have step (i j : ℕ) (hj : j < 3)
      (eq : 26 - (a + 2 * d) + i * d = 26 - (a + j * d)) :
      c (26 - (a + 2 * d) + i * d) = c (26 - (a + 2 * d)) := by
    rw [eq]
    exact (hm j hj).trans (hm 2 (by decide)).symm
  refine ⟨26 - (a + 2 * d), d, hd, by change 26 - (a + 2 * d) + 2 * d < 27; omega, ?_⟩
  intro i hi
  interval_cases i
  · exact step 0 2 (by decide) (by omega)
  · exact step 1 1 (by decide) (by omega)
  · exact step 2 0 (by decide) (by omega)

/-- Every 3-coloring of 27 consecutive positions contains a monochromatic
three-term arithmetic progression. -/
public theorem upper : UpperBound 3 3 27 := by
  intro c
  have centerLeft (f : ℕ → Fin 3) (left : f 12 = f 13) : HasMonoAP 3 3 27 f := by
    by_cases right : f 14 = f 13
    · refine ⟨12, 1, by decide, by decide, ?_⟩
      intro i hi
      interval_cases i
      · rfl
      · exact left.symm
      · exact right.trans left.symm
    obtain ⟨e, h₁, h₂⟩ := thirdColor (f 13) (f 14) (Ne.symm right)
    exact sound f (f 13) (f 14) e (Ne.symm right) h₁ h₂ cert33a [12, 13] [14] []
      (by simp [left]) (by simp) (by simp) checkA
  by_cases left : c 12 = c 13
  · exact centerLeft c left
  by_cases right : c 14 = c 13
  · exact unreflect c (centerLeft (fun p => c (26 - p)) right)
  by_cases same : c 14 = c 12
  · obtain ⟨e, h₁, h₂⟩ := thirdColor (c 13) (c 12) (Ne.symm left)
    exact sound c (c 13) (c 12) e (Ne.symm left) h₁ h₂ cert33b [13] [14, 12] []
      (by simp) (by simp [same]) (by simp) checkB
  exact sound c (c 13) (c 12) (c 14) (Ne.symm left) (Ne.symm right) (Ne.symm same)
    cert33c [13] [12] [14] (by simp) (by simp) (by simp) checkC

end LeapsInBounds.Proofs.VanDerWaerden33
