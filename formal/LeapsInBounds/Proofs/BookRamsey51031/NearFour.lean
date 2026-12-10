module

public import LeapsInBounds.Proofs.BookRamsey51031.NearBasics

/-!
# R(B_5, B_10) <= 31: the mixed histograms with four exceptional vertices

`13^1 14^27 15^3`, `13^2 14^27 15^2` and `13^3 14^27 15^1` are excluded with the tight-vertex identity (C) and
short counting arguments. Write `l_w`, `p_w` for the numbers of red neighbours of `w` of degree `13`, `15`.

* `13^1 14^27 15^3` (`sigma = 2`): a vertex `w` of degree `15` has `rho_w >= 3` and `rho_w = 1 - 2 (p_w - l_w)`, so
  it is adjacent to the vertex `x` of degree `13`. Then `rho_x = 5 - 2 * 3 < 0`.
* `13^2 14^27 15^2` (`sigma = 0`): a tight vertex `z` has `p_z - l_z = 1`, so it has a neighbour `w` of degree `15`,
  which needs `rho_w >= 5`; but `rho_w = -1 - 2 (p_w - l_w) <= 3`.
* `13^3 14^27 15^1` (`sigma = -2`): the vertex `w` of degree `15` has `rho_w = 2 l_w - 3`, so `l_w = 3`,
  `rho_w = 3` and no tight vertex is adjacent to `w`. A neighbour `v` of `w` of degree `14` has
  `rho_v = 2 (l_v - 1)` and is not tight, so `l_v >= 2`. The twelve such neighbours give at least `24` common
  neighbours of `w` with the three vertices of degree `13`, but each of these three red edges has at most `4`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

theorem no112 : NoHist vals [0, 0, 0, 1, 27, 3, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = 2 := by rw [sgm_hist G _ hcount hdeg]; decide
  have hQ : Qs G = 4 := by rw [Qs_hist G _ hcount hdeg]; decide
  have cl : clsN G (-1) = 1 := by rw [clsN_hist G _ hcount hdeg]; decide
  have ch : clsN G 1 = 3 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c2 : clsN G (-2) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  obtain ⟨z, hz⟩ := exists_tight G red blue hw (by rw [hQ]; norm_num)
  have n2 : ∀ u, nbC G u (-2) = 0 := fun u =>
    le_antisymm (by have := nbC_le G u (-2); rw [c2] at this; split_ifs at this <;> linarith) (nbC_nonneg G u _)
  -- every vertex of degree 15 has exactly one neighbour of degree 13
  have hi : ∀ w, dl G 14 w = 1 → nbC G w (-1) = 1 := by
    intro w hd
    have lb := rho_lb' G red blue hw hz (u := w) (by rw [hd]; norm_num)
    have r := rho5 G w
    rw [nbS_eq G hw, n2, hd, hs] at r
    rw [hd] at lb
    have a0 := ar_nonneg' G z w
    have b1 := nbC_le G w (-1)
    have b2 := nbC_nonneg G w 1
    rw [cl, hd] at b1
    norm_num at b1 lb
    linarith
  -- so the vertex of degree 13 has three neighbours of degree 15
  have sw := nbC_swap G 1 (-1)
  have e1 : ∑ w, (if dl G 14 w = 1 then nbC G w (-1) else 0) = 3 := by
    rw [← ch, clsN]
    apply sum_congr rfl
    intro w _
    split_ifs with h
    · exact hi w h
    · rfl
  rw [e1] at sw
  have e2 : ∑ x, (if dl G 14 x = -1 then nbC G x 1 else 0) ≤ 2 * clsN G (-1) := by
    rw [clsN, mul_sum]
    apply sum_le_sum
    intro x _
    split_ifs with h
    · have r := rho5 G x
      rw [nbS_eq G hw, n2, h, hs] at r
      have nn := rhoAct_nonneg G red blue x
      have b1 := nbC_le G x (-1)
      rw [cl, h] at b1
      norm_num at b1
      linarith
    · norm_num
  rw [cl] at e2
  linarith

theorem no157 : NoHist vals [0, 0, 0, 2, 27, 2, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = 0 := by rw [sgm_hist G _ hcount hdeg]; decide
  have hQ : Qs G = 4 := by rw [Qs_hist G _ hcount hdeg]; decide
  have cl : clsN G (-1) = 2 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c2 : clsN G (-2) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  obtain ⟨z, hz⟩ := exists_tight G red blue hw (by rw [hQ]; norm_num)
  have n2 : ∀ u, nbC G u (-2) = 0 := fun u =>
    le_antisymm (by have := nbC_le G u (-2); rw [c2] at this; split_ifs at this <;> linarith) (nbC_nonneg G u _)
  have dz : dl G 14 z = 0 := by simp [dl, hz.1]
  have rz := rho5 G z
  rw [nbS_eq G hw, n2, hz.2, dz, hs] at rz
  have pz : 0 < nbC G z 1 := by have := nbC_nonneg G z (-1); linarith
  obtain ⟨w, -, hwpos⟩ := exists_pos_of_sum_pos _ _ pz
  have hd : dl G 14 w = 1 := by
    by_contra h; simp [h] at hwpos
  have hadj : ar G z w = 1 := by
    rcases ar_zero_or_one G z w with a | a
    · simp [a] at hwpos
    · exact a
  have lb := rho_lb' G red blue hw hz (u := w) (by rw [hd]; norm_num)
  have r := rho5 G w
  rw [nbS_eq G hw, n2, hd, hs] at r
  rw [hd, hadj] at lb
  have b1 := nbC_le G w (-1)
  have b2 := nbC_nonneg G w 1
  rw [cl, hd] at b1
  norm_num at b1 lb
  linarith

theorem no192 : NoHist vals [0, 0, 0, 3, 27, 1, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = -2 := by rw [sgm_hist G _ hcount hdeg]; decide
  have hQ : Qs G = 4 := by rw [Qs_hist G _ hcount hdeg]; decide
  have cl : clsN G (-1) = 3 := by rw [clsN_hist G _ hcount hdeg]; decide
  have ch : clsN G 1 = 1 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c2 : clsN G (-2) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  obtain ⟨z, hz⟩ := exists_tight G red blue hw (by rw [hQ]; norm_num)
  have n2 : ∀ u, nbC G u (-2) = 0 := fun u =>
    le_antisymm (by have := nbC_le G u (-2); rw [c2] at this; split_ifs at this <;> linarith) (nbC_nonneg G u _)
  -- the vertex w of degree 15
  obtain ⟨w, -, hwpos⟩ := exists_pos_of_sum_pos univ (fun x => if dl G 14 x = 1 then (1 : ℤ) else 0)
    (by have := ch; rw [clsN] at this; rw [this]; norm_num)
  have hd : dl G 14 w = 1 := by
    by_contra h; simp [h] at hwpos
  have r := rho5 G w
  rw [nbS_eq G hw, n2, hd, hs] at r
  have b1 := nbC_le G w (-1)
  have b2 := nbC_nonneg G w 1
  have b3 := nbC_le G w 1
  rw [cl, hd] at b1
  rw [ch, hd] at b3
  norm_num at b1 b3
  have lbz := rho_lb' G red blue hw hz (u := w) (by rw [hd]; norm_num)
  rw [hd] at lbz
  have az := ar_nonneg' G z w
  norm_num at lbz
  have l3 : nbC G w (-1) = 3 := by linarith
  have p0 : nbC G w 1 = 0 := by linarith
  have rw3 : rhoAct G w = 3 := by linarith
  -- no tight vertex is adjacent to w
  have notight : ∀ v, Tight G 14 v → ar G w v = 0 := by
    intro v hv
    have lb := rho_lb' G red blue hw hv (u := w) (by rw [hd]; norm_num)
    rw [hd, rw3] at lb
    norm_num at lb
    rcases ar_zero_or_one G v w with a | a
    · rw [ar_symm G w v]; exact a
    · rw [a] at lb; norm_num at lb
  -- w is adjacent to every vertex of degree 13
  have alladj : ∀ x, dl G 14 x = -1 → ar G w x = 1 := by
    have e : ∑ x, (if dl G 14 x = -1 then (1 : ℤ) else 0) * (1 - ar G w x) = 0 := by
      have : ∑ x, (if dl G 14 x = -1 then (1 : ℤ) else 0) * (1 - ar G w x) = clsN G (-1) - nbC G w (-1) := by
        simp only [clsN, nbC, ← sum_sub_distrib]
        apply sum_congr rfl; intro x _; ring
      rw [this, cl, l3]; norm_num
    have nn : ∀ x ∈ univ, 0 ≤ (if dl G 14 x = -1 then (1 : ℤ) else 0) * (1 - ar G w x) := by
      intro x _
      have := ar_le_one G w x
      split_ifs
      · simp; linarith
      · simp
    intro x hx
    have h0 := (sum_eq_zero_iff_of_nonneg nn).mp e x (mem_univ x)
    simp only [hx, ite_true, one_mul] at h0
    linarith
  -- a neighbour of w of degree 14 has at least two neighbours of degree 13
  have two : ∀ v, ar G w v = 1 → dl G 14 v = 0 → 2 ≤ nbC G v (-1) := by
    intro v hv hdv
    have rv := rho5 G v
    rw [nbS_eq G hw, n2, hdv, hs] at rv
    have nt : ¬ Tight G 14 v := fun t => by have := notight v t; rw [hv] at this; norm_num at this
    have g2 := rho_ge_two G red blue hdv nt
    have bv := nbC_le G v 1
    rw [ch, hdv] at bv
    norm_num at bv
    have one : 1 ≤ nbC G v 1 := by
      rw [nbC]
      have : ar G v w * (if dl G 14 w = 1 then 1 else 0) = 1 := by rw [ar_symm G v w, hv, hd]; norm_num
      calc (1 : ℤ) = ar G v w * (if dl G 14 w = 1 then 1 else 0) := this.symm
        _ ≤ _ := single_le_sum (f := fun x => ar G v x * (if dl G 14 x = 1 then (1 : ℤ) else 0))
            (fun x _ => mul_nonneg (ar_nonneg' G v x) (by split_ifs <;> norm_num)) (mem_univ w)
    linarith
  -- count common neighbours of w with the vertices of degree 13
  have tot := nbC_total G hw w
  rw [n2, l3, p0] at tot
  have dw : degR G w = 15 := by have := hd; rw [dl] at this; linarith
  rw [dw] at tot
  have lower : 24 ≤ ∑ x, (if dl G 14 x = -1 then cRR G w x else 0) := by
    have e : ∑ x, (if dl G 14 x = -1 then cRR G w x else 0) = ∑ v, ar G w v * nbC G v (-1) := by
      have e1 : ∀ x, (if dl G 14 x = -1 then cRR G w x else 0) =
          ∑ v, ar G w v * (ar G v x * (if dl G 14 x = -1 then 1 else 0)) := by
        intro x
        rw [cRR]
        split_ifs
        · apply sum_congr rfl; intro v _; rw [ar_symm G x v]; ring
        · simp
      simp only [e1, nbC, mul_sum]
      exact sum_comm
    rw [e]
    have e2 : (24 : ℤ) = ∑ v, ar G w v * (2 * (if dl G 14 v = 0 then 1 else 0)) := by
      have : ∑ v, ar G w v * (2 * (if dl G 14 v = 0 then (1 : ℤ) else 0)) = 2 * nbC G w 0 := by
        rw [nbC, mul_sum]; apply sum_congr rfl; intro v _; ring
      rw [this]; linarith
    rw [e2]
    apply sum_le_sum
    intro v _
    rcases ar_zero_or_one G w v with a | a
    · rw [a]; simp
    · rw [a]
      by_cases hdv : dl G 14 v = 0
      · have := two v a hdv
        simp only [hdv, ite_true]; linarith
      · have := nbC_nonneg G v (-1)
        simp only [hdv, ite_false]; linarith
  have upper : ∑ x, (if dl G 14 x = -1 then cRR G w x else 0) ≤ 4 * clsN G (-1) := by
    rw [clsN, mul_sum]
    apply sum_le_sum
    intro x _
    split_ifs with hx
    · have adj : G.Adj w x := by
        have := alladj x hx
        by_contra h; simp [ar, h] at this
      have ne : w ≠ x := G.ne_of_adj adj
      obtain ⟨a1, -, -, -⟩ := counts_red G ne adj
      have nn := tdef_nonneg G red blue w x
      have e1 : ((CR : ℕ) : ℤ) = 4 := by decide
      rw [e1] at a1
      linarith
    · norm_num
  rw [cl] at upper
  linarith

end LeapsInBounds.Proofs.BookRamsey51031
