module

public import LeapsInBounds.Statements.VanDerWaerden
import Mathlib.Tactic.IntervalCases

/-!
# The upper bound W(2, 4) ≤ 35

The finite search certificates below are the two binary decision trees
`cert24a` and `cert24b` in [xor2k's Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/blob/5aab6e2bb08741992b0277a9a0d2f13de2f633b8/proofs/wp-values-of-the-van-der-waerden-numbers.lean#L407) (Apache-2.0).
The tree shapes and the progressions at the leaves are unchanged. Here the
leaves store the positive common difference directly. Each branch compares
a position with the color of position 17. Reflection handles the remaining
initial assignment.
-/

namespace LeapsInBounds.Proofs.VanDerWaerden24

open VanDerWaerden

private inductive Tree where
  | ap (start step : ℕ)
  | split (pos : ℕ) (same other : Tree)

/-- All positions of this progression have already been assigned to one side. -/
private def covered (k a d : ℕ) (xs : List ℕ) : Bool :=
  (List.range k).all fun i => xs.contains (a + i * d)

private def Tree.check (k n : ℕ) (xs ys : List ℕ) : Tree → Bool
  | .ap a d =>
    decide (0 < d ∧ a + (k - 1) * d < n) && (covered k a d xs || covered k a d ys)
  | .split p l r => l.check k n (p :: xs) ys && r.check k n xs (p :: ys)

private theorem sound (k n : ℕ) (hk : 0 < k) (c : ℕ → Fin 2) (color : Fin 2)
    (tree : Tree) (xs ys : List ℕ)
    (hx : ∀ j ∈ xs, c j = color) (hy : ∀ j ∈ ys, c j ≠ color)
    (ok : tree.check k n xs ys = true) : HasMonoAP 2 k n c := by
  induction tree generalizing xs ys with
  | ap a d =>
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at ok
    obtain ⟨⟨hd, hn⟩, h⟩ := ok
    have finish (s : List ℕ) (hits : covered k a d s = true)
        (uniform : ∀ i ∈ s, ∀ j ∈ s, c i = c j) : HasMonoAP 2 k n c := by
      simp only [covered, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hits
      refine ⟨a, d, hd, hn, fun i hi => uniform _ (hits i hi) _ ?_⟩
      simpa using hits 0 hk
    rcases h with h | h
    · exact finish xs h (fun i hi j hj => (hx i hi).trans (hx j hj).symm)
    · apply finish ys h
      intro i hi j hj
      have h₁ := hy i hi
      have h₂ := hy j hj
      omega
  | split p l r ihl ihr =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    by_cases h : c p = color
    · apply ihl (p :: xs) ys _ hy ok.1
      simpa [h] using hx
    · apply ihr xs (p :: ys) hx _ ok.2
      simpa [h] using hy

/- The following named subtrees reproduce xor2k's two certificates. -/

private def cSub1 : Tree :=
  (.split 22 (.split 4 (.ap 4 6) (.split 28 (.ap 10 6) (.split 25 (.split 19 (.ap 16 3) (.split
  9 (.split 1 (.ap 1 8) (.split 20 (.ap 10 5) (.split 12 (.split 6 (.ap 6 3) (.split 7 (.ap 7 5)
  (.split 5 (.split 0 (.ap 0 5) (.split 2 (.split 11 (.ap 9 1) (.split 13 (.ap 5 4) (.ap 1 6)))
  (.ap 0 2))) (.ap 4 1)))) (.ap 4 8)))) (.ap 4 5))) (.split 11 (.split 13 (.ap 11 2) (.split 23
  (.split 5 (.ap 5 6) (.split 19 (.ap 11 4) (.split 7 (.split 3 (.ap 3 4) (.split 2 (.split 6
  (.split 1 (.ap 1 5) (.split 8 (.split 9 (.ap 2 7) (.ap 4 5)) (.ap 3 5))) (.ap 3 1)) (.ap 2
  1))) (.ap 7 6)))) (.ap 13 5))) (.ap 4 7))))) (.split 26 (.split 20 (.split 5 (.ap 5 5) (.split
  23 (.ap 17 3) (.split 25 (.ap 10 5) (.split 24 (.split 3 (.ap 3 7) (.split 12 (.ap 12 4)
  (.split 28 (.ap 16 4) (.split 13 (.split 7 (.ap 7 3) (.split 1 (.split 9 (.split 11 (.ap 11 2)
  (.split 4 (.split 8 (.split 0 (.ap 0 8) (.split 6 (.ap 4 2) (.ap 0 6))) (.ap 5 3)) (.ap 4 7)))
  (.ap 3 2)) (.ap 1 2))) (.ap 13 5))))) (.ap 22 1))))) (.split 24 (.split 3 (.ap 3 7) (.split 31
  (.ap 10 7) (.split 19 (.split 13 (.ap 10 3) (.split 4 (.split 8 (.split 0 (.ap 0 8) (.split 6
  (.ap 4 2) (.split 9 (.split 7 (.ap 7 1) (.split 11 (.ap 8 1) (.split 12 (.ap 4 4) (.ap 0 6))))
  (.ap 0 3)))) (.ap 3 5)) (.ap 4 9))) (.split 21 (.split 11 (.ap 11 5) (.split 27 (.split 9 (.ap
  9 6) (.split 4 (.split 25 (.ap 24 1) (.split 13 (.split 7 (.ap 7 3) (.split 5 (.split 0 (.ap 0
  5) (.split 6 (.split 8 (.ap 4 2) (.split 2 (.split 28 (.split 29 (.ap 5 8) (.split 30 (.ap 21
  3) (.split 32 (.split 33 (.ap 6 9) (.ap 0 11)) (.ap 11 7)))) (.ap 22 3)) (.ap 2 6))) (.ap 0
  3))) (.ap 5 2))) (.ap 13 6))) (.ap 4 5))) (.ap 3 8))) (.ap 19 1))))) (.ap 18 2))) (.ap 14 4)))

private def cSub2 : Tree :=
  (.split 6 (.split 22 (.split 12 (.split 7 (.ap 7 5) (.split 9 (.ap 6 3) (.split 8 (.split 1
  (.ap 1 7) (.split 4 (.ap 4 4) (.ap 1 3))) (.ap 7 1)))) (.split 8 (.split 1 (.ap 1 7) (.split
  29 (.ap 8 7) (.split 28 (.split 34 (.ap 16 6) (.split 23 (.split 26 (.split 20 (.ap 17 3)
  (.split 24 (.ap 22 2) (.split 4 (.split 2 (.ap 2 2) (.split 11 (.split 5 (.ap 5 6) (.split 13
  (.ap 11 2) (.split 9 (.split 7 (.ap 6 1) (.split 3 (.split 0 (.ap 0 3) (.split 19 (.ap 11 4)
  (.ap 1 6))) (.ap 1 2))) (.ap 1 4)))) (.ap 2 9))) (.ap 4 10)))) (.ap 10 8)) (.ap 1 11)))
  (.split 19 (.split 13 (.ap 13 3) (.split 11 (.split 7 (.ap 7 4) (.split 4 (.split 2 (.ap 2 2)
  (.split 21 (.ap 6 5) (.ap 7 7))) (.ap 4 3))) (.ap 11 1))) (.ap 1 9))))) (.ap 8 2))) (.ap 10
  4)) (.ap 6 4))

private def cSub3 : Tree :=
  (.split 10 cSub1 cSub2)

private def cSub4 : Tree :=
  (.split 18 (.ap 15 1) cSub3)

private def cSub5 : Tree :=
  (.split 14 (.ap 14 1) cSub4)

private def cSub6 : Tree :=
  (.split 23 (.split 5 (.ap 5 6) (.split 29 (.ap 11 6) (.split 26 (.split 20 (.ap 17 3) (.split
  10 (.split 2 (.ap 2 8) (.split 21 (.ap 11 5) (.split 13 (.split 7 (.ap 7 3) (.split 8 (.ap 8
  5) (.split 6 (.split 1 (.ap 1 5) (.split 3 (.split 12 (.ap 10 1) (.split 14 (.ap 6 4) (.ap 2
  6))) (.ap 1 2))) (.ap 5 1)))) (.ap 5 8)))) (.ap 5 5))) (.split 12 (.split 14 (.ap 12 2)
  (.split 24 (.split 6 (.ap 6 6) (.split 20 (.ap 12 4) (.split 8 (.split 0 (.ap 0 8) (.split 4
  (.ap 4 4) (.split 2 (.split 3 (.split 7 (.ap 2 5) (.ap 4 1)) (.ap 3 1)) (.ap 0 2)))) (.ap 8
  6)))) (.ap 14 5))) (.ap 5 7))))) (.split 27 (.split 21 (.split 6 (.ap 6 5) (.split 24 (.ap 18
  3) (.split 26 (.ap 11 5) (.split 25 (.split 4 (.ap 4 7) (.split 13 (.ap 13 4) (.split 29 (.ap
  17 4) (.split 14 (.split 8 (.ap 8 3) (.split 2 (.split 10 (.split 12 (.ap 12 2) (.split 0
  (.split 5 (.split 7 (.ap 0 7) (.split 1 (.split 3 (.ap 0 1) (.split 9 (.ap 0 9) (.ap 6 3)))
  (.ap 1 6))) (.ap 5 7)) (.ap 0 4))) (.ap 4 2)) (.ap 2 2))) (.ap 14 5))))) (.ap 23 1)))))
  (.split 25 (.split 4 (.ap 4 7) (.split 32 (.ap 11 7) (.split 22 (.split 12 (.ap 12 5) (.split
  20 (.ap 16 2) (.split 28 (.split 10 (.ap 10 6) (.split 5 (.split 26 (.ap 25 1) (.split 14
  (.split 8 (.ap 8 3) (.split 0 (.split 6 (.split 1 (.ap 1 5) (.split 7 (.split 9 (.ap 0 9)
  (.split 3 (.split 29 (.split 30 (.ap 6 8) (.split 31 (.ap 22 3) (.split 33 (.ap 0 11) (.ap 12
  7)))) (.ap 23 3)) (.ap 3 6))) (.ap 1 3))) (.ap 6 2)) (.ap 0 4))) (.ap 14 6))) (.ap 5 5))) (.ap
  4 8)))) (.split 20 (.split 14 (.ap 11 3) (.split 5 (.split 9 (.split 0 (.ap 0 9) (.split 1
  (.ap 1 8) (.split 7 (.ap 5 2) (.ap 0 7)))) (.ap 4 5)) (.ap 5 9))) (.ap 20 1))))) (.ap 19 2)))
  (.ap 15 4)))

private def cSub7 : Tree :=
  (.split 7 (.split 23 (.split 13 (.split 8 (.ap 8 5) (.split 10 (.ap 7 3) (.split 9 (.split 2
  (.ap 2 7) (.split 5 (.ap 5 4) (.ap 2 3))) (.ap 8 1)))) (.split 9 (.split 2 (.ap 2 7) (.split
  30 (.ap 9 7) (.split 3 (.split 5 (.ap 3 2) (.split 8 (.split 6 (.ap 6 1) (.split 10 (.ap 7 1)
  (.split 0 (.split 12 (.split 4 (.ap 4 4) (.split 14 (.ap 12 2) (.ap 2 4))) (.ap 10 1)) (.ap 0
  5)))) (.ap 2 3))) (.split 27 (.split 0 (.ap 0 9) (.split 1 (.split 25 (.ap 1 8) (.split 20
  (.split 14 (.ap 14 3) (.split 12 (.split 8 (.ap 8 4) (.split 5 (.split 22 (.ap 12 5) (.split 6
  (.split 4 (.ap 4 1) (.split 24 (.ap 6 6) (.split 26 (.ap 17 3) (.split 28 (.split 29 (.split
  31 (.split 33 (.ap 18 5) (.ap 0 11)) (.ap 4 9)) (.ap 8 7)) (.ap 19 3))))) (.ap 6 8))) (.ap 5
  3))) (.ap 12 1))) (.ap 15 5))) (.ap 0 1))) (.ap 3 8))))) (.ap 9 2))) (.ap 11 4)) (.ap 7 4))

private def cSub8 : Tree :=
  (.split 11 cSub6 cSub7)

private def cSub9 : Tree :=
  (.split 19 (.ap 16 1) cSub8)

private def cSub10 : Tree :=
  (.split 20 (.ap 12 4) (.split 10 (.split 3 (.ap 3 7) (.split 14 (.ap 10 2) (.split 31 (.ap 10
  7) (.split 11 (.split 9 (.ap 9 1) (.split 13 (.ap 10 1) (.split 8 (.split 0 (.ap 0 8) (.split
  4 (.ap 4 4) (.split 6 (.ap 6 2) (.ap 0 3)))) (.ap 3 5)))) (.split 7 (.split 2 (.ap 2 5)
  (.split 8 (.split 0 (.ap 0 8) (.split 1 (.split 4 (.ap 4 4) (.split 5 (.split 6 (.ap 6 2) (.ap
  0 2)) (.ap 2 1))) (.ap 0 1))) (.ap 2 6))) (.ap 3 4)))))) (.split 5 (.split 25 (.split 26
  (.split 19 (.ap 5 7) (.split 21 (.split 11 (.ap 11 5) (.split 7 (.split 2 (.ap 2 5) (.split 13
  (.ap 13 4) (.split 9 (.split 1 (.ap 1 8) (.split 3 (.ap 3 2) (.split 0 (.split 4 (.split 6
  (.ap 4 1) (.split 8 (.ap 0 8) (.ap 3 5))) (.ap 1 1)) (.ap 0 1)))) (.ap 9 2)))) (.ap 7 4)))
  (.ap 18 1))) (.split 2 (.split 7 (.ap 2 5) (.split 34 (.split 23 (.split 1 (.ap 1 11) (.split
  4 (.split 3 (.ap 2 1) (.split 8 (.ap 4 4) (.split 9 (.ap 2 7) (.ap 7 1)))) (.ap 1 3))) (.split
  29 (.split 19 (.ap 19 5) (.split 11 (.split 8 (.ap 2 3) (.split 9 (.split 1 (.ap 1 8) (.split
  4 (.split 3 (.ap 2 1) (.split 13 (.ap 5 4) (.ap 1 6))) (.ap 1 3))) (.ap 7 1))) (.ap 11 4)))
  (.ap 20 3))) (.ap 10 8))) (.ap 2 8))) (.ap 10 5)) (.ap 5 5))))

private def cSub11 : Tree :=
  (.split 21 (.split 22 (.split 7 (.ap 7 5) (.split 27 (.ap 12 5) (.split 25 (.split 13 (.ap 13
  4) (.split 19 (.ap 16 3) (.split 1 (.split 9 (.ap 1 8) (.split 0 (.split 11 (.split 6 (.ap 6
  5) (.split 8 (.split 4 (.ap 4 4) (.split 5 (.split 2 (.ap 2 3) (.split 10 (.split 14 (.ap 8 3)
  (.ap 9 5)) (.ap 4 3))) (.ap 4 1))) (.ap 6 1))) (.ap 7 4)) (.ap 0 9))) (.ap 1 6)))) (.split 26
  (.split 11 (.ap 11 5) (.split 3 (.split 4 (.split 8 (.ap 4 4) (.split 10 (.ap 4 6) (.split 9
  (.split 6 (.ap 3 3) (.split 5 (.split 2 (.ap 2 1) (.split 13 (.ap 9 4) (.split 14 (.split 19
  (.ap 5 7) (.ap 7 6)) (.ap 6 4)))) (.ap 5 1))) (.ap 8 1)))) (.ap 4 7)) (.ap 3 4))) (.ap 24
  1))))) (.split 20 (.split 8 (.ap 8 4) (.split 1 (.split 29 (.split 25 (.ap 17 4) (.split 23
  (.split 11 (.ap 11 6) (.split 4 (.split 14 (.ap 14 3) (.split 5 (.split 10 (.split 7 (.ap 1 3)
  (.split 3 (.split 2 (.ap 2 1) (.split 6 (.ap 3 1) (.split 9 (.split 13 (.ap 5 8) (.split 19
  (.ap 17 2) (.ap 7 6))) (.ap 6 1)))) (.ap 3 4))) (.ap 10 4)) (.ap 5 3))) (.ap 4 7))) (.ap 22
  1))) (.ap 8 7)) (.ap 1 7))) (.ap 18 2))) (.ap 15 3))

private def cSub12 : Tree :=
  (.split 24 cSub10 cSub11)

private def cSub13 : Tree :=
  (.split 9 (.split 21 (.split 13 (.ap 9 4) (.split 14 (.split 23 (.split 2 (.ap 2 7) (.split 19
  (.ap 17 2) (.split 20 (.ap 14 3) (.split 30 (.ap 9 7) (.split 24 (.split 22 (.ap 21 1) (.split
  25 (.split 1 (.ap 1 8) (.split 7 (.split 0 (.ap 0 7) (.split 3 (.split 5 (.ap 3 2) (.split 6
  (.split 8 (.ap 6 1) (.ap 1 7)) (.ap 0 6))) (.ap 0 1))) (.ap 1 6))) (.ap 15 5))) (.ap 12
  6)))))) (.split 8 (.split 11 (.ap 8 3) (.split 10 (.split 7 (.ap 7 1) (.split 3 (.split 19
  (.split 4 (.ap 4 5) (.split 24 (.ap 3 7) (.split 6 (.split 0 (.ap 0 3) (.split 2 (.ap 2 4)
  (.split 25 (.split 1 (.ap 1 8) (.split 22 (.ap 16 3) (.split 20 (.split 26 (.ap 8 6) (.split
  28 (.split 29 (.ap 17 4) (.split 30 (.split 31 (.split 32 (.split 33 (.ap 9 8) (.ap 0 11))
  (.ap 2 10)) (.ap 4 9)) (.ap 12 6))) (.ap 13 5))) (.ap 18 2)))) (.ap 4 7)))) (.ap 6 6)))) (.ap
  11 4)) (.ap 3 4))) (.ap 10 1))) (.ap 8 5))) (.ap 12 1))) (.ap 12 3)) (.ap 9 3))

private def cSub14 : Tree :=
  (.split 12 cSub12 cSub13)

private def cSub15 : Tree :=
  (.split 18 cSub9 cSub14)

private def cSub16 : Tree :=
  (.split 11 (.ap 11 3) (.split 23 (.ap 14 3) (.split 8 (.split 2 (.ap 2 6) (.split 9 (.split 26
  (.ap 8 6) (.split 10 (.split 7 (.ap 7 1) (.split 12 (.ap 8 2) (.split 21 (.split 13 (.ap 9 4)
  (.split 28 (.split 32 (.split 24 (.ap 20 4) (.split 6 (.split 4 (.ap 4 2) (.split 25 (.split 1
  (.ap 1 8) (.split 3 (.split 0 (.ap 0 3) (.split 15 (.ap 3 6) (.split 19 (.split 22 (.ap 19 3)
  (.split 29 (.ap 17 4) (.split 30 (.split 31 (.split 33 (.ap 9 8) (.ap 0 11)) (.ap 4 9)) (.ap
  12 6)))) (.ap 1 6)))) (.ap 1 1))) (.ap 4 7))) (.ap 6 6))) (.split 22 (.split 19 (.ap 19 1)
  (.split 1 (.split 5 (.split 15 (.ap 1 7) (.ap 11 4)) (.ap 5 7)) (.ap 1 6))) (.ap 2 10))) (.ap
  13 5))) (.ap 11 5)))) (.ap 2 8))) (.ap 2 7))) (.split 13 (.split 9 (.split 5 (.ap 5 4) (.split
  2 (.split 21 (.ap 9 4) (.split 6 (.split 10 (.ap 2 4) (.split 26 (.split 27 (.ap 6 7) (.split
  24 (.split 19 (.ap 9 5) (.split 3 (.split 0 (.ap 0 3) (.split 12 (.ap 3 3) (.split 4 (.split 1
  (.ap 1 1) (.split 15 (.split 22 (.ap 20 2) (.split 25 (.split 28 (.split 30 (.ap 15 5) (.split
  31 (.split 32 (.ap 14 6) (.split 33 (.ap 6 9) (.ap 0 11))) (.ap 1 10))) (.ap 1 9)) (.ap 16
  3))) (.ap 0 5))) (.ap 4 4)))) (.ap 3 8))) (.ap 18 3))) (.ap 11 5))) (.ap 6 5))) (.ap 2 3)))
  (.split 2 (.split 10 (.split 6 (.ap 2 4) (.split 1 (.split 7 (.split 4 (.ap 4 3) (.split 12
  (.ap 2 5) (.ap 4 4))) (.ap 6 1)) (.ap 1 5))) (.ap 8 1)) (.ap 2 7))) (.ap 8 5)))))

private def cSub17 : Tree :=
  (.split 22 (.split 12 (.split 7 (.ap 7 5) (.split 27 (.ap 12 5) (.split 13 (.split 11 (.ap 11
  1) (.split 15 (.ap 12 1) (.split 3 (.split 19 (.split 31 (.split 4 (.ap 4 9) (.split 25 (.ap
  13 6) (.ap 4 7))) (.split 23 (.split 21 (.ap 17 2) (.split 1 (.split 6 (.split 9 (.ap 3 3)
  (.ap 9 6)) (.ap 6 5)) (.ap 1 10))) (.ap 7 8))) (.ap 7 4)) (.ap 3 4)))) (.split 6 (.split 10
  (.split 2 (.ap 2 4) (.split 8 (.ap 8 2) (.split 3 (.split 9 (.ap 3 3) (.split 0 (.split 11
  (.split 23 (.split 5 (.ap 5 6) (.split 1 (.split 24 (.ap 3 7) (.split 21 (.split 19 (.ap 17 2)
  (.split 25 (.split 28 (.split 29 (.ap 11 6) (.split 30 (.ap 3 9) (.split 31 (.ap 1 10) (.split
  32 (.split 33 (.ap 0 11) (.ap 24 3)) (.ap 8 8))))) (.ap 16 4)) (.ap 7 6))) (.ap 18 3))) (.ap 1
  4))) (.ap 2 7)) (.ap 7 2)) (.ap 0 9))) (.ap 3 5)))) (.ap 7 3)) (.ap 6 7))))) (.split 8 (.split
  11 (.ap 8 3) (.split 24 (.split 15 (.split 1 (.ap 1 7) (.split 6 (.split 29 (.ap 8 7) (.split
  2 (.split 4 (.ap 2 2) (.split 10 (.ap 2 4) (.split 7 (.split 5 (.ap 5 1) (.split 9 (.ap 6 1)
  (.ap 9 1))) (.ap 1 3)))) (.ap 2 9))) (.ap 1 5))) (.split 9 (.split 19 (.ap 9 5) (.split 7
  (.split 6 (.ap 6 1) (.split 0 (.split 1 (.split 10 (.ap 7 1) (.split 5 (.split 3 (.ap 3 2)
  (.split 13 (.ap 5 4) (.ap 10 3))) (.ap 5 5))) (.ap 1 5)) (.ap 0 6))) (.ap 7 4))) (.ap 9 3)))
  (.ap 12 4))) (.ap 8 4))) (.ap 16 2))

private def cSub18 : Tree :=
  (.split 20 cSub16 cSub17)

private def cSub19 : Tree :=
  (.split 12 (.split 20 (.split 22 (.split 7 (.ap 7 5) (.split 27 (.ap 12 5) (.split 21 (.split
  19 (.ap 19 1) (.split 23 (.ap 20 1) (.split 15 (.split 31 (.split 13 (.split 4 (.ap 4 9)
  (.split 9 (.ap 9 4) (.ap 4 5))) (.split 1 (.split 8 (.ap 1 7) (.ap 8 5)) (.ap 1 6))) (.ap 19
  4)) (.ap 15 4)))) (.split 0 (.split 24 (.split 26 (.ap 20 2) (.split 11 (.split 28 (.split 4
  (.ap 4 8) (.split 31 (.split 10 (.ap 10 7) (.split 1 (.split 2 (.split 3 (.ap 0 1) (.split 6
  (.split 13 (.split 15 (.ap 11 2) (.split 9 (.split 5 (.ap 5 4) (.split 25 (.ap 1 8) (.split 23
  (.split 29 (.ap 2 9) (.split 32 (.ap 2 10) (.split 33 (.ap 0 11) (.ap 15 6)))) (.ap 21 2))))
  (.ap 9 6))) (.ap 7 3)) (.ap 6 4))) (.ap 2 8)) (.ap 1 3))) (.ap 16 5))) (.ap 7 7)) (.ap 11 5)))
  (.ap 18 3)) (.ap 0 7))))) (.split 10 (.split 26 (.split 23 (.ap 17 3) (.split 19 (.split 5
  (.ap 5 7) (.split 32 (.split 33 (.ap 12 7) (.split 28 (.split 1 (.ap 1 9) (.split 4 (.ap 4 8)
  (.split 24 (.ap 20 4) (.split 21 (.split 15 (.ap 15 2) (.split 6 (.split 8 (.ap 6 2) (.ap 1
  7)) (.ap 6 9))) (.ap 21 1))))) (.ap 18 5))) (.ap 5 9))) (.split 13 (.split 11 (.ap 10 1)
  (.split 15 (.split 5 (.ap 5 5) (.split 8 (.split 6 (.ap 6 2) (.split 1 (.split 21 (.split 9
  (.ap 9 4) (.split 2 (.split 4 (.split 0 (.ap 0 4) (.split 3 (.ap 1 1) (.ap 0 3))) (.ap 4 5))
  (.ap 2 7))) (.ap 6 5)) (.ap 1 5))) (.ap 5 3))) (.ap 11 4))) (.ap 13 3)))) (.ap 14 4)) (.ap 10
  4))) (.ap 14 2)) (.ap 12 2))

private def cert24a : Tree :=
  (.split 15 cSub5 cSub15)

private def cert24b : Tree :=
  (.split 14 cSub18 cSub19)

private theorem checkA : cert24a.check 4 35 [16, 17] [] = true := by decide +kernel
private theorem checkB : cert24b.check 4 35 [17] [18, 16] = true := by decide +kernel

/-- Reflect a four-term progression in the interval from 0 to 34. -/
private theorem unreflect (c : ℕ → Fin 2) (h : HasMonoAP 2 4 35 (fun p => c (34 - p))) :
    HasMonoAP 2 4 35 c := by
  obtain ⟨a, d, hd, hn, hm⟩ := h
  change a + 3 * d < 35 at hn
  have step (i j : ℕ) (hj : j < 4)
      (eq : 34 - (a + 3 * d) + i * d = 34 - (a + j * d)) :
      c (34 - (a + 3 * d) + i * d) = c (34 - (a + 3 * d)) := by
    rw [eq]
    exact (hm j hj).trans (hm 3 (by decide)).symm
  refine ⟨34 - (a + 3 * d), d, hd, by change 34 - (a + 3 * d) + 3 * d < 35; omega, ?_⟩
  intro i hi
  interval_cases i
  · exact step 0 3 (by decide) (by omega)
  · exact step 1 2 (by decide) (by omega)
  · exact step 2 1 (by decide) (by omega)
  · exact step 3 0 (by decide) (by omega)

/-- Every 2-coloring of 35 consecutive positions has a monochromatic
four-term arithmetic progression. -/
public theorem upper : UpperBound 2 4 35 := by
  intro c
  have caseA (f : ℕ → Fin 2) (h : f 16 = f 17) : HasMonoAP 2 4 35 f := by
    exact sound 4 35 (by decide) f (f 17) cert24a [16, 17] []
      (by simp [h]) (by simp) checkA
  by_cases left : c 16 = c 17
  · exact caseA c left
  by_cases right : c 18 = c 17
  · exact unreflect c (caseA (fun p => c (34 - p)) right)
  exact sound 4 35 (by decide) c (c 17) cert24b [17] [18, 16]
    (by simp) (by simp [left, right]) checkB

end LeapsInBounds.Proofs.VanDerWaerden24
