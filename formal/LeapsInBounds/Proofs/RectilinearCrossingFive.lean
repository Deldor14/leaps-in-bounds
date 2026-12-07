module

public import LeapsInBounds.Statements.RectilinearCrossing
import Mathlib.Tactic

/-!
# Five points force a crossing

For each of the five quadruples form the product of its four oriented triangle
determinants, with the indices within each triangle in increasing order. The
product over all quadruples is a nonzero square, since every triple occurs
twice. A positive quadruple product gives a two-versus-two affine dependence,
hence two intersecting segments. This certifies the elementary bound listed
via Brodsky, Durocher and Gethner by Leaps in Bounds.
-/

namespace LeapsInBounds.Proofs.RectilinearCrossingFive

open RectilinearCrossing Set

private abbrev Plane := ℝ × ℝ

private def orient (a b c : Plane) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem orient_ne_zero {a b c : Plane} (hab : a ≠ b)
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set Plane)) : orient a b c ≠ 0 := by
  intro hd
  apply hcol
  have rep : ∃ t : ℝ, c = t • (b - a) + a := by
    unfold orient at hd
    by_cases h : b.1 - a.1 = 0
    · have h' : b.2 - a.2 ≠ 0 := by
        intro hz
        exact hab (Prod.ext (by linarith) (by linarith))
      refine ⟨(c.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
      · change c.1 = _ / _ * (b.1 - a.1) + a.1
        rw [h, mul_zero, zero_add]
        rw [h, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
        linarith [hd.resolve_left h']
      · change c.2 = _ / _ * (b.2 - a.2) + a.2
        field_simp
        ring
    · refine ⟨(c.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
      · change c.1 = _ / _ * (b.1 - a.1) + a.1
        field_simp
        ring
      · change c.2 = _ / _ * (b.2 - a.2) + a.2
        field_simp
        linarith only [hd]
  apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))).mpr
  refine ⟨b - a, fun z hz => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact rep

/-- Normalizing two coefficients of the same sign gives a point of the segment. -/
private theorem mem_normalized (a b : Plane) {A B : ℝ} (h : 0 < A * B) :
    (A + B)⁻¹ • (A • a + B • b) ∈ segment ℝ a b := by
  have hs : A + B ≠ 0 := by
    rcases mul_pos_iff.mp h with hh | hh <;> linarith
  have hdiv {X Y : ℝ} (hxy : 0 < X * Y) : 0 ≤ X / (X + Y) := by
    rcases mul_pos_iff.mp hxy with hh | hh
    · exact div_nonneg hh.1.le (add_nonneg hh.1.le hh.2.le)
    · exact div_nonneg_of_nonpos hh.1.le (add_nonpos hh.1.le hh.2.le)
  refine ⟨A / (A + B), B / (A + B), hdiv h, ?_, ?_, ?_⟩
  · simpa [add_comm B A] using hdiv (by simpa [mul_comm] using h : 0 < B * A)
  · rw [← add_div, div_self hs]
  · simp [smul_add, smul_smul, div_eq_inv_mul]

private theorem meet {a b c d : Plane} {A B C D : ℝ}
    (hab : 0 < A * B) (hcd : 0 < C * D) (hs : A + B + C + D = 0)
    (hv : A • a + B • b + C • c + D • d = 0) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
  refine ⟨_, mem_normalized a b hab, ?_⟩
  have hsum : C + D = -(A + B) := by linarith
  have hvec : C • c + D • d = -(A • a + B • b) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = A • a + B • b + C • c + D • d := by abel
      _ = 0 := hv
  simpa only [hsum, hvec, inv_neg, neg_smul, smul_neg, neg_neg] using mem_normalized c d hcd

private theorem positive_quad {n : ℕ} (p : Fin n → Plane) {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hp : 0 < orient (p a) (p b) (p c) * orient (p a) (p b) (p d) *
      orient (p a) (p c) (p d) * orient (p b) (p c) (p d)) :
    (crossingPairs p).Nonempty := by
  let A := orient (p b) (p c) (p d)
  let B := -orient (p a) (p c) (p d)
  let C := orient (p a) (p b) (p d)
  let D := -orient (p a) (p b) (p c)
  have hs : A + B + C + D = 0 := by simp only [A, B, C, D, orient]; ring
  have hv : A • p a + B • p b + C • p c + D • p d = 0 := by
    apply Prod.ext <;> simp [A, B, C, D, orient] <;> ring
  have hprod : 0 < A * B * C * D := by dsimp [A, B, C, D]; nlinarith only [hp]
  have pairs : (0 < A * B ∧ 0 < C * D) ∨ (0 < A * C ∧ 0 < B * D) ∨
      (0 < A * D ∧ 0 < B * C) := by
    simp only [mul_pos_iff, mul_neg_iff] at hprod ⊢
    tauto
  rcases pairs with h | h | h
  · exact ⟨(a, b, c, d), hab, hcd, hab.trans hbc, hbc.ne, (hbc.trans hcd).ne, meet h.1 h.2 hs hv⟩
  · refine ⟨(a, c, b, d), hab.trans hbc, hbc.trans hcd, hab, hbc.ne', hcd.ne,
      meet h.1 h.2 (by linarith) ?_⟩
    convert hv using 1
    abel
  · refine ⟨(a, d, b, c), hab.trans (hbc.trans hcd), hbc, hab, (hbc.trans hcd).ne', hcd.ne',
      meet h.1 h.2 (by linarith) ?_⟩
    convert hv using 1
    abel

/-- Every five points in general position in the plane give intersecting disjoint edges. -/
public theorem crossing_exists (p : Fin 5 → ℝ × ℝ) (hg : GeneralPosition p) :
    (crossingPairs p).Nonempty := by
  let t (a b c : Fin 5) := orient (p a) (p b) (p c)
  have h (a b c : Fin 5) (hab : a < b) (hbc : b < c) : t a b c ≠ 0 :=
    orient_ne_zero (hg.1.ne hab.ne) (hg.2 a b c hab.ne (lt_trans hab hbc).ne hbc.ne)
  let q (a b c d : Fin 5) := t a b c * t a b d * t a c d * t b c d
  have allpos : 0 < q 0 1 2 3 * q 0 1 2 4 * q 0 1 3 4 * q 0 2 3 4 * q 1 2 3 4 := by
    have sq : 0 < (t 0 1 2 * t 0 1 3 * t 0 1 4 * t 0 2 3 * t 0 2 4 *
        t 0 3 4 * t 1 2 3 * t 1 2 4 * t 1 3 4 * t 2 3 4) ^ 2 := by
      apply sq_pos_of_ne_zero
      repeat' apply mul_ne_zero
      all_goals exact h _ _ _ (by decide) (by decide)
    convert sq using 1
    dsimp only [q]
    ring
  by_contra no
  have nonpos (a b c d : Fin 5) (h1 : a < b) (h2 : b < c) (h3 : c < d) : q a b c d ≤ 0 :=
    le_of_not_gt fun hp => no (positive_quad p h1 h2 h3 hp)
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (nonpos 0 1 2 3 (by decide) (by decide) (by decide))
      (nonpos 0 1 2 4 (by decide) (by decide) (by decide)))
      (mul_nonneg_of_nonpos_of_nonpos (nonpos 0 1 3 4 (by decide) (by decide) (by decide))
        (nonpos 0 2 3 4 (by decide) (by decide) (by decide))))
    (nonpos 1 2 3 4 (by decide) (by decide) (by decide))
  exact allpos.not_ge (by simpa only [mul_assoc] using hn)

public theorem lower : RectilinearCrossing.LowerBound 5 1 := by
  intro p hp
  exact (crossing_exists p hp).ncard_pos

end LeapsInBounds.Proofs.RectilinearCrossingFive
