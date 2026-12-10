module

public import LeapsInBounds.Proofs.BookRamsey51031.NearUniv

/-!
# R(B_5, B_10) <= 31: the histograms `14^27 15^4`, `14^29 15^2`, `13 14^29 15` and `12 13 14^28 15`

In each of these histograms `Q > 0`, so a tight vertex `z` exists (`exists_tight`). Its row deficit is `0`, so
by `rho5` the degree excesses of its neighbours sum to `(sigma + 2) / 2 > 0`, and `z` has a neighbour `u` of
degree `15`. By identity (C), `rho_u >= 2 + 1 + 2 = 5` (`rho_lb'`). But `rho5` gives
`rho_u = sigma - 1 - 2 (k_15(u) - k_13(u))`, where `k_d(u)` is the number of neighbours of `u` of degree `d`,
and this is at most `3` in each case. `12 13 14^28 15` needs one more step (`no341`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

/-- A tight vertex `z` with `k_15(z) > 0` and no vertex of degree `12` give a vertex of degree `15` whose row
deficit is at least `5`, while `rho5` gives it as `sigma - 1 - 2 k_15(u) + 2 k_13(u)`. -/
theorem tight_nb15 (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 1)
    (c2 : clsN G (-2) = 0) {z : Fin Cell.N} (hz : Tight G 14 z) (hpos : 0 < nbC G z 1) :
    ∃ u, 5 ≤ sgm G 14 - 1 - 2 * nbC G u 1 + 2 * nbC G u (-1) := by
  obtain ⟨u, -, hu⟩ := exists_pos_of_sum_pos univ
    (fun x => ar G z x * (if dl G 14 x = 1 then (1 : ℤ) else 0)) hpos
  have du : dl G 14 u = 1 := by
    by_contra h; simp [h] at hu
  have azu : ar G z u = 1 := by
    rcases ar_zero_or_one G z u with a | a
    · simp [a] at hu
    · exact a
  have lb := rho_lb' G red blue hw hz (u := u) (by rw [du]; norm_num)
  rw [du, azu] at lb
  have ru := rho5 G u
  rw [nbS_eq G hw, nbC_zero G c2, du] at ru
  exact ⟨u, by norm_num at lb; linarith⟩

/-- `14^27 15^4`. -/
theorem no053 : NoHist vals [0, 0, 0, 0, 27, 4, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = 4 := by rw [sgm_hist G _ hcount hdeg]; decide
  have hQ : Qs G = 4 := by rw [Qs_hist G _ hcount hdeg]; decide
  have c2 : clsN G (-2) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c1 : clsN G (-1) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  obtain ⟨z, hz⟩ := exists_tight G red blue hw (by rw [hQ]; norm_num)
  have rz := rho5 G z
  rw [nbS_eq G hw, nbC_zero G c2, nbC_zero G c1, hz.2, show dl G 14 z = 0 by simp [dl, hz.1], hs] at rz
  obtain ⟨u, hu⟩ := tight_nb15 G red blue hw c2 hz (by linarith)
  rw [hs, nbC_zero G c1] at hu
  have := nbC_nonneg G u 1
  linarith

/-- `14^29 15^2`. -/
theorem no063 : NoHist vals [0, 0, 0, 0, 29, 2, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = 2 := by rw [sgm_hist G _ hcount hdeg]; decide
  have hQ : Qs G = 2 := by rw [Qs_hist G _ hcount hdeg]; decide
  have c2 : clsN G (-2) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c1 : clsN G (-1) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  obtain ⟨z, hz⟩ := exists_tight G red blue hw (by rw [hQ]; norm_num)
  have rz := rho5 G z
  rw [nbS_eq G hw, nbC_zero G c2, nbC_zero G c1, hz.2, show dl G 14 z = 0 by simp [dl, hz.1], hs] at rz
  obtain ⟨u, hu⟩ := tight_nb15 G red blue hw c2 hz (by linarith)
  rw [hs, nbC_zero G c1] at hu
  have := nbC_nonneg G u 1
  linarith

/-- `13 14^29 15`. -/
theorem no117 : NoHist vals [0, 0, 0, 1, 29, 1, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = 0 := by rw [sgm_hist G _ hcount hdeg]; decide
  have hQ : Qs G = 2 := by rw [Qs_hist G _ hcount hdeg]; decide
  have c2 : clsN G (-2) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c1 : clsN G (-1) = 1 := by rw [clsN_hist G _ hcount hdeg]; decide
  obtain ⟨z, hz⟩ := exists_tight G red blue hw (by rw [hQ]; norm_num)
  have rz := rho5 G z
  rw [nbS_eq G hw, nbC_zero G c2, hz.2, show dl G 14 z = 0 by simp [dl, hz.1], hs] at rz
  have nz := nbC_nonneg G z (-1)
  obtain ⟨u, hu⟩ := tight_nb15 G red blue hw c2 hz (by linarith)
  rw [hs] at hu
  have h1 := nbC_nonneg G u 1
  have h2 := nbC_le G u (-1)
  rw [c1] at h2
  have h3 : (if dl G 14 u = -1 then (1 : ℤ) else 0) ≥ 0 := by split_ifs <;> norm_num
  linarith

/-- `12 13 14^28 15`. Let `w` have degree `15`. By `rho5`, `rho_w <= 3`, so no tight vertex is adjacent to `w`.
A neighbour `v` of `w` of degree `14` is then not tight, so `rho_v >= 2`, and `rho5` forces `v` to be adjacent
to the vertex of degree `12`. That vertex has only `12` neighbours, but `w` has at least `13` neighbours of
degree `14`. -/
theorem no341 : NoHist vals [0, 0, 1, 1, 28, 1, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = -2 := by rw [sgm_hist G _ hcount hdeg]; decide
  have c2 : clsN G (-2) = 1 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c1 : clsN G (-1) = 1 := by rw [clsN_hist G _ hcount hdeg]; decide
  have cp : clsN G 1 = 1 := by rw [clsN_hist G _ hcount hdeg]; decide
  -- the vertex w of degree 15
  obtain ⟨w, -, hwpos⟩ := exists_pos_of_sum_pos univ (fun u => if dl G 14 u = 1 then (1 : ℤ) else 0)
    (by have := cp; rw [clsN] at this; rw [this]; norm_num)
  have dw : dl G 14 w = 1 := by
    by_contra h; simp [h] at hwpos
  have w1 : nbC G w 1 = 0 := by
    have h1 := nbC_le G w 1
    rw [cp, dw] at h1
    have h2 := nbC_nonneg G w 1
    simp only [ite_true] at h1
    linarith
  have w2 : nbC G w (-1) ≤ 1 := by
    have h := nbC_le G w (-1)
    rw [c1, dw] at h
    norm_num at h
    exact h
  have w3 : nbC G w (-2) ≤ 1 := by
    have h := nbC_le G w (-2)
    rw [c2, dw] at h
    norm_num at h
    exact h
  have rw5 := rho5 G w
  rw [nbS_eq G hw, dw, hs, w1] at rw5
  -- no tight vertex is adjacent to w
  have nz : ∀ z, Tight G 14 z → ar G z w = 0 := by
    intro z hz
    rcases ar_zero_or_one G z w with a | a
    · exact a
    · have lb := rho_lb' G red blue hw hz (u := w) (by rw [dw]; norm_num)
      rw [dw, a] at lb
      norm_num at lb
      linarith
  -- every neighbour of w of degree 14 has a neighbour of degree 12
  have key : ∀ v, ar G w v * (if dl G 14 v = 0 then (1 : ℤ) else 0) ≤
      (if dl G 14 v = 0 then nbC G v (-2) else 0) := by
    intro v
    by_cases dv : dl G 14 v = 0
    · simp only [dv, ite_true, mul_one]
      rcases ar_zero_or_one G w v with a | a
      · rw [a]; exact nbC_nonneg G v _
      · rw [a]
        have nt : ¬ Tight G 14 v := fun hv => by
          have := nz v hv
          rw [ar_symm, a] at this
          norm_num at this
        have r2 := rho_ge_two G red blue dv nt
        have rv := rho5 G v
        rw [nbS_eq G hw, dv, hs] at rv
        have v1 : 1 ≤ nbC G v 1 := by
          have h := single_le_sum (f := fun x => ar G v x * (if dl G 14 x = 1 then (1 : ℤ) else 0))
            (fun x _ => mul_nonneg (ar_nonneg' G v x) (by split_ifs <;> norm_num)) (mem_univ w)
          simp only [dw, ite_true, mul_one] at h
          rw [ar_symm, a] at h
          exact h
        have v2 : nbC G v (-1) ≤ 1 := by
          have h := nbC_le G v (-1)
          rw [c1, dv] at h
          norm_num at h
          exact h
        linarith
    · simp [dv]
  have s := sum_le_sum (fun v (_ : v ∈ univ) => key v)
  have e1 : ∑ v, ar G w v * (if dl G 14 v = 0 then (1 : ℤ) else 0) = nbC G w 0 := rfl
  have e2 : ∑ v, (if dl G 14 v = 0 then nbC G v (-2) else 0) =
      ∑ x, (if dl G 14 x = -2 then nbC G x 0 else 0) := nbC_swap G 0 (-2)
  have b12 : ∀ x ∈ (univ : Finset (Fin Cell.N)), (if dl G 14 x = -2 then nbC G x 0 else 0) ≤
      12 * (if dl G 14 x = -2 then (1 : ℤ) else 0) := by
    intro x _
    by_cases dx : dl G 14 x = -2
    · simp only [dx, ite_true, mul_one]
      have t := nbC_total G hw x
      have d := dx
      rw [dl] at d
      have n1 := nbC_nonneg G x (-2)
      have n2 := nbC_nonneg G x (-1)
      have n3 := nbC_nonneg G x 1
      linarith
    · simp [dx]
  have s12 := sum_le_sum b12
  rw [← mul_sum] at s12
  have e3 : ∑ x, (if dl G 14 x = -2 then (1 : ℤ) else 0) = 1 := c2
  rw [e3] at s12
  have tw := nbC_total G hw w
  have dg : degR G w = 15 := by
    have := dw
    rw [dl] at this
    linarith
  rw [e1, e2] at s
  linarith

end LeapsInBounds.Proofs.BookRamsey51031
