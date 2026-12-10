module

public import LeapsInBounds.Proofs.BookRamsey51031.NearTight

/-!
# R(B_5, B_10) <= 31: the near-regular histograms with at least ten tight vertices

For a histogram with all degrees in `12..15`, `Q > 0` and `3 Q + |sigma + 2| >= 20`, there are at least ten tight
vertices (`tight_card`), and the second trace inequality fails for every `18 <= m <= 30` (`noHist_tight`). This
covers `14^(31-2k) 15^(2k)` for `k = 3, ..., 6`, `13^(2k) 14^(31-2k)` for `k = 3, 4, 5`, `12^1 13^4 14^26`,
`12^1 13^6 14^24` and the mixed histograms `13^l 14^(31-l-p) 15^p` with `l + p >= 6` other than `13^4 14^25 15^2`.

For `12^1 14^30` the eighteen vertices not adjacent to the vertex of degree `12` are tight (`no315`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

/-- A histogram with degrees in `12..15`, at least ten tight vertices by `tight_card`, and no admissible
dimension in the second trace inequality, does not occur. -/
theorem noHist_tight (hv : List ℕ) (z0 : hv.getD 0 0 = 0) (z1 : hv.getD 1 0 = 0) (z6 : hv.getD 6 0 = 0)
    (z7 : hv.getD 7 0 = 0) (z8 : hv.getD 8 0 = 0) (σ Q : ℤ)
    (hσ : ∑ i ∈ range 9, (((10 + i : ℕ) : ℤ) - 14) * (hv.getD i 0 : ℤ) = σ)
    (hQ : ∑ i ∈ range 9, (((10 + i : ℕ) : ℤ) - 14) ^ 2 * (hv.getD i 0 : ℤ) = Q)
    (hpos : 0 < Q) (hbig : 20 ≤ 3 * Q + |σ + 2|)
    (hob : ∀ m : ℕ, m ≤ 30 → 18 ≤ m → ¬ SecondIneq σ Q m) : NoHist vals hv := by
  intro G _ red blue hdeg hcount
  have hw := window G hv hcount hdeg z0 z1 z6 z7 z8
  have hs : sgm G 14 = σ := by rw [sgm_hist G hv hcount hdeg, hσ]
  have hQ' : Qs G = Q := by rw [Qs_hist G hv hcount hdeg, hQ]
  obtain ⟨z, hz⟩ := exists_tight G red blue hw (by rw [hQ']; exact hpos)
  have tc := tight_card G red blue hw hz
  rw [hs, hQ'] at tc
  exact near_false G red blue σ Q hs hQ' (by omega) hob

theorem no012 : NoHist vals [0, 0, 0, 0, 19, 12, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 12 12 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no019 : NoHist vals [0, 0, 0, 0, 21, 10, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 10 10 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no028 : NoHist vals [0, 0, 0, 0, 23, 8, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 8 8 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no040 : NoHist vals [0, 0, 0, 0, 25, 6, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 6 6 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no084 : NoHist vals [0, 0, 0, 1, 21, 9, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 8 10 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no092 : NoHist vals [0, 0, 0, 1, 23, 7, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 6 8 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no101 : NoHist vals [0, 0, 0, 1, 25, 5, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 4 6 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no133 : NoHist vals [0, 0, 0, 2, 21, 8, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 6 10 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no140 : NoHist vals [0, 0, 0, 2, 23, 6, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 4 8 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no149 : NoHist vals [0, 0, 0, 2, 25, 4, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 2 6 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no180 : NoHist vals [0, 0, 0, 3, 23, 5, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 2 8 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no187 : NoHist vals [0, 0, 0, 3, 25, 3, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl 0 6 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no252 : NoHist vals [0, 0, 0, 6, 25, 0, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl (-6) 6 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no270 : NoHist vals [0, 0, 0, 8, 23, 0, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl (-8) 8 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no278 : NoHist vals [0, 0, 0, 10, 21, 0, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl (-10) 10 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no389 : NoHist vals [0, 0, 1, 4, 26, 0, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl (-6) 8 (by decide) (by decide) (by decide) (by norm_num) (by decide)

theorem no402 : NoHist vals [0, 0, 1, 6, 24, 0, 0, 0, 0] :=
  noHist_tight _ rfl rfl rfl rfl rfl (-8) 10 (by decide) (by decide) (by decide) (by norm_num) (by decide)

/-- `12^1 14^30`: the eighteen vertices not adjacent to the vertex of degree `12` are tight. -/
theorem no315 : NoHist vals [0, 0, 1, 0, 30, 0, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = -2 := by rw [sgm_hist G _ hcount hdeg]; decide
  have hQ : Qs G = 4 := by rw [Qs_hist G _ hcount hdeg]; decide
  have c2 : clsN G (-2) = 1 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c1 : clsN G (-1) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c0 : clsN G 0 = 30 := by rw [clsN_hist G _ hcount hdeg]; decide
  have cp : clsN G 1 = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  have nz : ∀ u d, clsN G d = 0 → nbC G u d = 0 := fun u d h =>
    le_antisymm (by have := nbC_le G u d; rw [h] at this; split_ifs at this <;> linarith) (nbC_nonneg G u _)
  -- the vertex x of degree 12
  obtain ⟨x, -, hxpos⟩ := exists_pos_of_sum_pos univ (fun x => if dl G 14 x = -2 then (1 : ℤ) else 0)
    (by have := c2; rw [clsN] at this; rw [this]; norm_num)
  have hx : dl G 14 x = -2 := by
    by_contra h; simp [h] at hxpos
  have x2 : nbC G x (-2) = 0 := by
    have := nbC_le G x (-2)
    rw [c2, hx] at this
    norm_num at this
    exact le_antisymm this (nbC_nonneg G x _)
  have tot := nbC_total G hw x
  rw [x2, nz x _ c1, nz x _ cp] at tot
  have dx : degR G x = 12 := by have := hx; rw [dl] at this; linarith
  rw [dx] at tot
  -- a vertex of degree 14 not adjacent to x is tight
  have tight : ∀ v, dl G 14 v = 0 → ar G x v = 0 → Tight G 14 v := by
    intro v hv hadj
    have r := rho5 G v
    rw [nbS_eq G hw, nz v _ c1, nz v _ cp, hv, hs] at r
    have b := nbC_le G v (-2)
    have n := nbC_nonneg G v (-2)
    have e : nbC G v (-2) = 0 := by
      apply le_antisymm _ n
      rw [nbC]
      apply sum_nonpos
      intro y _
      by_cases hy : dl G 14 y = -2
      · have yx : y = x := by
          by_contra hne
          have h2 : (2 : ℤ) ≤ clsN G (-2) := by
            rw [clsN, ← add_sum_erase univ _ (mem_univ x), ← add_sum_erase _ _ (mem_erase.mpr ⟨hne, mem_univ y⟩)]
            simp only [hx, hy, ite_true]
            have : 0 ≤ ∑ w ∈ (univ.erase x).erase y, (if dl G 14 w = -2 then (1 : ℤ) else 0) :=
              sum_nonneg (fun w _ => by split_ifs <;> norm_num)
            linarith
          rw [c2] at h2; norm_num at h2
        rw [yx, ar_symm G v x, hadj]; simp
      · simp [hy]
    refine ⟨by have := hv; rw [dl] at this; linarith, ?_⟩
    rw [e] at r; linarith
  have t18 : (18 : ℤ) ≤ #(tightSet G) := by
    have e : (18 : ℤ) = ∑ v, (if dl G 14 v = 0 then (1 : ℤ) else 0) * (1 - ar G x v) := by
      have : ∑ v, (if dl G 14 v = 0 then (1 : ℤ) else 0) * (1 - ar G x v) = clsN G 0 - nbC G x 0 := by
        simp only [clsN, nbC, ← sum_sub_distrib]
        apply sum_congr rfl; intro v _; ring
      rw [this, c0]; linarith
    rw [e, tightSet, card_filter]
    push_cast
    apply sum_le_sum
    intro v _
    by_cases hv : dl G 14 v = 0
    · rcases ar_zero_or_one G x v with a | a
      · simp [hv, a, tight v hv a]
      · simp only [hv, a, ite_true, sub_self, mul_zero]
        split_ifs <;> norm_num
    · simp only [hv, ite_false, zero_mul]
      split_ifs <;> norm_num
  exact near_false G red blue (-2) 4 hs hQ (by omega) (by decide)

end LeapsInBounds.Proofs.BookRamsey51031
