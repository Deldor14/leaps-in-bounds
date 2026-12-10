module

public import LeapsInBounds.Proofs.BookRamsey51031.NearPlain

/-!
# R(B_5, B_10) <= 31: histograms with degrees in `12..16` and many tight vertices

Let all degrees lie in `12..16`, so `delta = degree - 14` lies in `-2..2`, and let `z` be a tight vertex. By
identity (C) and `0 <= ∑_{u ~ z} D_uv <= rho_v`, a vertex of degree `16` has `rho >= 8 + 4 A_zu`, which is
`4` more than the bound `2 + delta + 2 |delta| A_zu` of the other classes (`rho_lb16`). Summing as in
`tight_card` gives `2 t >= 3 Q + |sigma + 2| + 4 k_16`, where `k_16` is the number of vertices of degree `16`
(`tight_card16`). If `Q > 0` a tight vertex exists (`exists_tight16`).

`windowCheck` accepts a histogram over `vals = [10, ..., 18]` with no degree outside `12..16`, `Q > 0`,
`3 Q + |sigma + 2| + 4 k_16 >= 20` and the second trace inequality false for every `18 <= m <= 30`; then
`t >= 10` and `near_false` applies (`window_sound`). `window_ok` covers the `124` histograms of `windowList`
by one kernel evaluation.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

theorem lb_arith16 (d r S a : ℤ) (h1 : -2 ≤ d) (h2 : d ≤ 2) (ha : a = 0 ∨ a = 1) (nn : 0 ≤ r) (s0 : 0 ≤ S)
    (s1 : S ≤ r) (par : r % 2 = d % 2) (c : 2 * S = r - 2 * d - d ^ 2 + 2 * (3 * d + d ^ 2) * a)
    (nt : ¬ (d = 0 ∧ r = 0)) : 2 + d + 2 * |d| * a + (if d = 2 then 4 else 0) ≤ r := by
  have hd : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> rcases ha with rfl | rfl <;> norm_num at c nt ⊢ <;> omega

/-- Four times the indicator of degree `16`. -/
def i16 (d : ℤ) : ℤ := if d = 2 then 4 else 0

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

section Valid
variable (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
  (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
include red blue

/-- Lower bound on the row deficits in the window `12..16`, given one tight vertex `z`. -/
theorem rho_lb16 (hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 2) {z : Fin Cell.N} (hz : Tight G 14 z)
    (u : Fin Cell.N) :
    2 + dl G 14 u - (if Tight G 14 u then 2 else 0) + 2 * |dl G 14 u| * ar G z u + i16 (dl G 14 u) ≤
      rhoAct G u := by
  have c := C5 G red blue hz u
  have s0 := nbD_nonneg G red blue z u
  have s1 := nbD_le G red blue z u
  have par := rho_parity G u
  have nn := rhoAct_nonneg G red blue u
  have tu : Tight G 14 u ↔ dl G 14 u = 0 ∧ rhoAct G u = 0 := by
    simp only [Tight, dl]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, b⟩
  obtain ⟨h1, h2⟩ := hw u
  by_cases t : Tight G 14 u
  · have t' := tu.mp t
    simp only [t, ite_true, t'.1, t'.2, i16]
    norm_num
  · simp only [t, ite_false, sub_zero, i16]
    rw [tu] at t
    have := lb_arith16 _ _ _ _ h1 h2 (ar_zero_or_one G z u) nn s0 s1 par c t
    linarith

/-- In the window `12..16`: `2 t >= 3 Q + |sigma + 2| + ∑ i16`. -/
theorem tight_card16 (hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 2) {z : Fin Cell.N} (hz : Tight G 14 z) :
    3 * Qs G + |sgm G 14 + 2| + ∑ u, i16 (dl G 14 u) ≤ 2 * (#(tightSet G) : ℤ) := by
  have h := sum_le_sum (fun u (_ : u ∈ univ) => rho_lb16 G red blue hw hz u)
  rw [rho_total] at h
  have t1 : ∑ u, (if Tight G 14 u then (2 : ℤ) else 0) = 2 * (#(tightSet G) : ℤ) := by
    rw [tightSet, card_filter]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    split_ifs <;> simp
  have e1 : ∑ u, (2 + dl G 14 u - (if Tight G 14 u then 2 else 0) + 2 * |dl G 14 u| * ar G z u +
      i16 (dl G 14 u)) = 62 + sgm G 14 - 2 * (#(tightSet G) : ℤ) + 2 * ∑ u, |dl G 14 u| * ar G z u +
      ∑ u, i16 (dl G 14 u) := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, t1, sgm, mul_assoc,
      ← mul_sum]
    rw [cardN]
    ring
  rw [e1] at h
  have rz := rho5 G z
  have dz : dl G 14 z = 0 := by simp [dl, hz.1]
  rw [hz.2, dz] at rz
  have e2 : |nbS G 14 z| ≤ ∑ u, |dl G 14 u| * ar G z u := by
    rw [nbS]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl (fun u _ => ?_)))
    rw [abs_mul, abs_of_nonneg (ar_nonneg' G z u), mul_comm]
  have e3 : sgm G 14 + 2 = 2 * nbS G 14 z := by linarith
  rw [e3, abs_mul, abs_two]
  linarith

/-- In the window `12..16`, a tight vertex exists if some degree is not `14`. -/
theorem exists_tight16 (hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 2) (hQ : 0 < Qs G) : ∃ z, Tight G 14 z := by
  by_contra hne
  have none : ∀ u, ¬ Tight G 14 u := fun u hu => hne ⟨u, hu⟩
  have lb : ∀ u, 2 + dl G 14 u - 2 * dl G 14 u ^ 2 ≤ rhoAct G u := by
    intro u
    have par := rho_parity G u
    have nn := rhoAct_nonneg G red blue u
    have t := none u
    have tu : Tight G 14 u ↔ dl G 14 u = 0 ∧ rhoAct G u = 0 := by
      simp only [Tight, dl]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, b⟩
    rw [tu] at t
    obtain ⟨h1, h2⟩ := hw u
    generalize dl G 14 u = d at *
    generalize rhoAct G u = r at *
    interval_cases d <;> norm_num at t ⊢ <;> omega
  have h := sum_le_sum (fun u (_ : u ∈ univ) => lb u)
  rw [rho_total] at h
  have e1 : ∑ u, (2 + dl G 14 u - 2 * dl G 14 u ^ 2) = 62 + sgm G 14 - 2 * Qs G := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sgm, Qs, mul_sum]
    rw [cardN]; ring
  rw [e1] at h
  linarith

end Valid

/-- The histogram check: degrees in `12..16`, `Q > 0`, at least ten tight vertices by `tight_card16`, and no
admissible dimension in the second trace inequality. -/
def windowCheck (hv : List ℕ) : Bool :=
  decide (kz hv 0 = 0) && decide (kz hv 1 = 0) && decide (kz hv 7 = 0) && decide (kz hv 8 = 0) &&
    decide (0 < QH hv) && decide (20 ≤ 3 * QH hv + |sgmH hv + 2| + 4 * kz hv 6) &&
    (List.range' 18 13).all (fun m => !decide (SecondIneq (sgmH hv) (QH hv) m))

theorem window_sound (hv : List ℕ) (h : windowCheck hv = true) : NoHist vals hv := by
  intro G _ red blue hdeg hcount
  simp only [windowCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨k0, k1⟩, k7⟩, k8⟩, hQ⟩, hbig⟩, hob⟩ := h
  have hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 2 := by
    intro u
    obtain ⟨i, hi, hd, hk⟩ := class_of G hv hcount hdeg u
    rw [hd, dz]
    interval_cases i <;> simp_all
  have hs := sgm_H G hv hcount hdeg
  have hq := Qs_H G hv hcount hdeg
  have h16 : ∑ u, i16 (dl G 14 u) = 4 * kz hv 6 := by
    rw [sum_dl G hv hcount hdeg i16]
    simp only [s9, i16, dz]
    norm_num
  obtain ⟨z, hz⟩ := exists_tight16 G red blue hw (by rw [hq]; exact hQ)
  have tc := tight_card16 G red blue hw hz
  rw [hs, hq, h16] at tc
  have ht : 10 ≤ #(tightSet G) := by
    have : (10 : ℤ) ≤ #(tightSet G) := by omega
    exact_mod_cast this
  refine near_false G red blue (sgmH hv) (QH hv) hs hq ht ?_
  intro m h30 h18
  exact hob m (List.mem_range'_1.mpr ⟨h18, by omega⟩)

/-- The `124` histograms with degrees in `12..16` that `windowCheck` accepts (`73` with degrees in `12..15`,
`51` with one or two vertices of degree `16`). -/
def windowList : List (List ℕ) := [
  [0, 0, 0, 0, 11, 20, 0, 0, 0], [0, 0, 0, 0, 13, 18, 0, 0, 0], [0, 0, 0, 0, 15, 16, 0, 0, 0],
  [0, 0, 0, 0, 17, 14, 0, 0, 0], [0, 0, 1, 0, 14, 16, 0, 0, 0], [0, 0, 0, 7, 15, 9, 0, 0, 0],
  [0, 0, 0, 9, 17, 5, 0, 0, 0], [0, 0, 0, 4, 13, 14, 0, 0, 0], [0, 0, 0, 6, 15, 10, 0, 0, 0],
  [0, 0, 0, 8, 17, 6, 0, 0, 0], [0, 0, 1, 0, 16, 14, 0, 0, 0], [0, 0, 0, 1, 11, 19, 0, 0, 0],
  [0, 0, 0, 3, 13, 15, 0, 0, 0], [0, 0, 0, 5, 15, 11, 0, 0, 0], [0, 0, 0, 7, 17, 7, 0, 0, 0],
  [0, 0, 0, 9, 19, 3, 0, 0, 0], [0, 0, 0, 2, 13, 16, 0, 0, 0], [0, 0, 0, 4, 15, 12, 0, 0, 0],
  [0, 0, 0, 6, 17, 8, 0, 0, 0], [0, 0, 0, 8, 19, 4, 0, 0, 0], [0, 0, 1, 0, 18, 12, 0, 0, 0],
  [0, 0, 0, 1, 13, 17, 0, 0, 0], [0, 0, 0, 3, 15, 13, 0, 0, 0], [0, 0, 0, 5, 17, 9, 0, 0, 0],
  [0, 0, 0, 7, 19, 5, 0, 0, 0], [0, 0, 0, 9, 21, 1, 0, 0, 0], [0, 0, 0, 2, 15, 14, 0, 0, 0],
  [0, 0, 0, 4, 17, 10, 0, 0, 0], [0, 0, 0, 6, 19, 6, 0, 0, 0], [0, 0, 0, 8, 21, 2, 0, 0, 0],
  [0, 0, 1, 0, 20, 10, 0, 0, 0], [0, 0, 0, 1, 15, 15, 0, 0, 0], [0, 0, 0, 3, 17, 11, 0, 0, 0],
  [0, 0, 0, 5, 19, 7, 0, 0, 0], [0, 0, 0, 7, 21, 3, 0, 0, 0], [0, 0, 0, 2, 17, 12, 0, 0, 0],
  [0, 0, 0, 4, 19, 8, 0, 0, 0], [0, 0, 0, 6, 21, 4, 0, 0, 0], [0, 0, 1, 0, 22, 8, 0, 0, 0],
  [0, 0, 0, 1, 17, 13, 0, 0, 0], [0, 0, 0, 3, 19, 9, 0, 0, 0], [0, 0, 0, 5, 21, 5, 0, 0, 0],
  [0, 0, 0, 7, 23, 1, 0, 0, 0], [0, 0, 0, 2, 19, 10, 0, 0, 0], [0, 0, 0, 4, 21, 6, 0, 0, 0],
  [0, 0, 0, 6, 23, 2, 0, 0, 0], [0, 0, 1, 0, 24, 6, 0, 0, 0], [0, 0, 0, 1, 19, 11, 0, 0, 0],
  [0, 0, 0, 3, 21, 7, 0, 0, 0], [0, 0, 0, 5, 23, 3, 0, 0, 0], [0, 0, 0, 4, 23, 4, 0, 0, 0],
  [0, 0, 1, 2, 28, 0, 0, 0, 0], [0, 0, 1, 0, 26, 4, 0, 0, 0], [0, 0, 0, 5, 25, 1, 0, 0, 0],
  [0, 0, 1, 0, 28, 2, 0, 0, 0], [0, 0, 1, 3, 16, 11, 0, 0, 0], [0, 0, 1, 2, 16, 12, 0, 0, 0],
  [0, 0, 1, 1, 16, 13, 0, 0, 0], [0, 0, 1, 3, 18, 9, 0, 0, 0], [0, 0, 1, 2, 18, 10, 0, 0, 0],
  [0, 0, 1, 1, 18, 11, 0, 0, 0], [0, 0, 1, 3, 20, 7, 0, 0, 0], [0, 0, 1, 2, 20, 8, 0, 0, 0],
  [0, 0, 1, 1, 20, 9, 0, 0, 0], [0, 0, 1, 3, 22, 5, 0, 0, 0], [0, 0, 1, 2, 22, 6, 0, 0, 0],
  [0, 0, 1, 1, 22, 7, 0, 0, 0], [0, 0, 1, 3, 24, 3, 0, 0, 0], [0, 0, 1, 2, 24, 4, 0, 0, 0],
  [0, 0, 1, 1, 24, 5, 0, 0, 0], [0, 0, 1, 3, 26, 1, 0, 0, 0], [0, 0, 1, 2, 26, 2, 0, 0, 0],
  [0, 0, 1, 1, 26, 3, 0, 0, 0], [0, 0, 0, 0, 15, 14, 2, 0, 0], [0, 0, 0, 0, 17, 12, 2, 0, 0],
  [0, 0, 0, 0, 14, 16, 1, 0, 0], [0, 0, 0, 0, 19, 10, 2, 0, 0], [0, 0, 0, 0, 16, 14, 1, 0, 0],
  [0, 0, 0, 0, 21, 8, 2, 0, 0], [0, 0, 0, 0, 18, 12, 1, 0, 0], [0, 0, 0, 0, 23, 6, 2, 0, 0],
  [0, 0, 0, 0, 20, 10, 1, 0, 0], [0, 0, 0, 0, 25, 4, 2, 0, 0], [0, 0, 0, 4, 26, 0, 1, 0, 0],
  [0, 0, 0, 0, 22, 8, 1, 0, 0], [0, 0, 0, 0, 27, 2, 2, 0, 0], [0, 0, 0, 0, 24, 6, 1, 0, 0],
  [0, 0, 0, 0, 26, 4, 1, 0, 0], [0, 0, 0, 5, 16, 9, 1, 0, 0], [0, 0, 0, 1, 17, 11, 2, 0, 0],
  [0, 0, 0, 2, 14, 14, 1, 0, 0], [0, 0, 0, 4, 16, 10, 1, 0, 0], [0, 0, 0, 1, 14, 15, 1, 0, 0],
  [0, 0, 0, 3, 16, 11, 1, 0, 0], [0, 0, 0, 5, 18, 7, 1, 0, 0], [0, 0, 0, 1, 19, 9, 2, 0, 0],
  [0, 0, 0, 2, 16, 12, 1, 0, 0], [0, 0, 0, 4, 18, 8, 1, 0, 0], [0, 0, 0, 1, 16, 13, 1, 0, 0],
  [0, 0, 0, 3, 18, 9, 1, 0, 0], [0, 0, 0, 5, 20, 5, 1, 0, 0], [0, 0, 0, 1, 21, 7, 2, 0, 0],
  [0, 0, 0, 2, 18, 10, 1, 0, 0], [0, 0, 0, 4, 20, 6, 1, 0, 0], [0, 0, 0, 1, 18, 11, 1, 0, 0],
  [0, 0, 0, 3, 20, 7, 1, 0, 0], [0, 0, 0, 5, 22, 3, 1, 0, 0], [0, 0, 0, 1, 23, 5, 2, 0, 0],
  [0, 0, 0, 2, 20, 8, 1, 0, 0], [0, 0, 0, 4, 22, 4, 1, 0, 0], [0, 0, 0, 1, 20, 9, 1, 0, 0],
  [0, 0, 0, 3, 22, 5, 1, 0, 0], [0, 0, 0, 5, 24, 1, 1, 0, 0], [0, 0, 0, 1, 25, 3, 2, 0, 0],
  [0, 0, 0, 2, 22, 6, 1, 0, 0], [0, 0, 0, 4, 24, 2, 1, 0, 0], [0, 0, 0, 1, 22, 7, 1, 0, 0],
  [0, 0, 0, 3, 24, 3, 1, 0, 0], [0, 0, 0, 1, 27, 1, 2, 0, 0], [0, 0, 0, 2, 24, 4, 1, 0, 0],
  [0, 0, 0, 1, 24, 5, 1, 0, 0], [0, 0, 0, 3, 26, 1, 1, 0, 0], [0, 0, 0, 2, 26, 2, 1, 0, 0],
  [0, 0, 0, 1, 26, 3, 1, 0, 0]]

theorem window_all : windowList.all windowCheck = true := by decide +kernel

/-- None of the histograms of `windowList` occurs. -/
theorem window_ok : ∀ hv ∈ windowList, NoHist vals hv :=
  fun hv h => window_sound hv (List.all_eq_true.mp window_all hv h)

end LeapsInBounds.Proofs.BookRamsey51031
