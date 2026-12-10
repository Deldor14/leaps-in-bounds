module

public import LeapsInBounds.Proofs.BookRamsey51031.NearUniv

/-!
# R(B_5, B_10) <= 31: the near-regular histograms with fewer than ten tight vertices

* `13^4 14^25 15^2` (`no216`): there are at least nine tight vertices. With exactly nine, every row deficit
  attains its lower bound. A vertex `x` of degree `13` then has row deficit `1`, its deficiency neighbour `p` is
  universal of degree `14` with row deficit `2`, and `half_univ` gives a second universal vertex. Two universal
  vertices would have nine common neighbours.
* `13^4 14^27` (`no218`): the four vertices of degree `13` span three edges and there are eight or nine tight
  vertices. A *leaf* (a vertex of degree `13` with one neighbour of degree `13`) has row deficit `1`, and its
  deficiency neighbour is a universal vertex `w` of degree `13`, the same for all leaves. Counting the common
  neighbours of a leaf and `w` shows that every leaf is adjacent to `w` and that `w` has no other neighbour of
  degree `13`. Then the fourth vertex of degree `13` has no neighbour of degree `13`, which is impossible.
* `13^2 14^29` (`no160`): let `x`, `y` be the vertices of degree `13`; there are `9 - D_xy` tight vertices. If
  `x`, `y` are not adjacent, both have row deficit `1` and the same universal deficiency neighbour `p`, and
  `half_univ` gives a second universal vertex. If `x`, `y` are adjacent, counting the common neighbours of a
  vertex with `x` and with `y` shows that there is no universal vertex. Then `half_univ` bounds the deficits
  towards `x` and `y`, and their sum is too small.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

/-- `13^4 14^25 15^2`. -/
theorem no216 : NoHist vals [0, 0, 0, 4, 25, 2, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = -2 := by rw [sgm_hist G _ hcount hdeg]; decide
  have hQ : Qs G = 6 := by rw [Qs_hist G _ hcount hdeg]; decide
  have cm : clsN G (-1) = 4 := by rw [clsN_hist G _ hcount hdeg]; decide
  obtain ⟨z0, hz0⟩ := exists_tight G red blue hw (by rw [hQ]; norm_num)
  have tc := tight_card G red blue hw hz0
  rw [hs, hQ] at tc
  norm_num at tc
  by_cases h10 : 10 ≤ #(tightSet G)
  · exact near_false G red blue (-2) 6 hs hQ h10 (by decide)
  have t9 : (#(tightSet G) : ℤ) = 9 := by omega
  -- every row deficit attains its lower bound
  have lbn : ∀ u ∈ (univ : Finset (Fin Cell.N)),
      0 ≤ rhoAct G u - (2 + dl G 14 u - (if Tight G 14 u then 2 else 0)) := by
    intro u _
    have := rho_lb G red blue hw hz0 u
    have : 0 ≤ 2 * |dl G 14 u| * ar G z0 u :=
      mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (ar_nonneg' G z0 u)
    linarith
  have tot : ∑ u, (rhoAct G u - (2 + dl G 14 u - (if Tight G 14 u then 2 else 0))) = 0 := by
    have t1 : ∑ u, (if Tight G 14 u then (2 : ℤ) else 0) = 2 * (#(tightSet G) : ℤ) := by
      rw [tight_count, mul_sum]
      apply sum_congr rfl
      intro u _
      split_ifs <;> simp
    have rt := rho_total G
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, t1]
    have cn := cardN
    have sg : ∑ u, dl G 14 u = sgm G 14 := rfl
    rw [rt, sg, hs, hQ, t9, cn]
    norm_num
  have eq : ∀ u, rhoAct G u = 2 + dl G 14 u - (if Tight G 14 u then 2 else 0) := by
    intro u
    have := (sum_eq_zero_iff_of_nonneg lbn).mp tot u (mem_univ u)
    linarith
  -- a vertex of degree different from 14 has no tight neighbour
  have iso : ∀ u, dl G 14 u ≠ 0 → ∀ z, Tight G 14 z → ar G z u = 0 := by
    intro u hu z hz
    have h1 := rho_lb' G red blue hw hz hu
    have nt : ¬ Tight G 14 u := fun h => hu (by simp [dl, h.1])
    have h2 := eq u
    simp only [nt, ite_false] at h2
    have a0 : 0 < |dl G 14 u| := abs_pos.mpr hu
    rcases ar_zero_or_one G z u with a | a
    · exact a
    · rw [a] at h1; linarith
  -- a vertex x of degree 13 and its deficiency neighbour p
  obtain ⟨x, -, hxpos⟩ := exists_pos_of_sum_pos univ (fun x => if dl G 14 x = -1 then (1 : ℤ) else 0)
    (by have := cm; rw [clsN] at this; rw [this]; norm_num)
  have hx : dl G 14 x = -1 := by
    by_contra h; simp [h] at hxpos
  have ntx : ¬ Tight G 14 x := fun h => by
    have : dl G 14 x = 0 := by simp [dl, h.1]
    rw [hx] at this; norm_num at this
  have rx : rhoAct G x = 1 := by
    have := eq x
    simp only [ntx, ite_false, hx] at this
    linarith
  obtain ⟨p, hp1, -, hpu, -⟩ := leaf_univ G red blue hx rx
  have dp : dl G 14 p = 0 := by
    by_contra h
    have := iso p h z0 hz0
    rw [hpu z0 hz0] at this
    norm_num at this
  have rp : rhoAct G p = 2 := by
    have := eq p
    simp only [hpu.not_tight, ite_false, dp] at this
    linarith
  -- half of the row deficit of p lies on x
  have big : rhoAct G p ≤ 2 * ∑ u, (if dl G 14 u = -1 then (1 : ℤ) else 0) * tdef G p u := by
    have : tdef G p x ≤ ∑ u, (if dl G 14 u = -1 then (1 : ℤ) else 0) * tdef G p u := by
      have h := single_le_sum (f := fun u => (if dl G 14 u = -1 then (1 : ℤ) else 0) * tdef G p u)
        (fun u _ => mul_nonneg (by split_ifs <;> norm_num) (tdef_nonneg G red blue p u)) (mem_univ x)
      simpa only [hx, ite_true, one_mul] using h
    rw [tdef_symm' G p x, hp1] at this
    rw [rp]
    linarith
  obtain ⟨q, hq, -, hqu⟩ := half_univ G red blue dp (fun u => if dl G 14 u = -1 then (1 : ℤ) else 0)
    (fun u => by split_ifs <;> simp)
    (fun u hu z hz => iso u (by
      by_contra h
      simp [h] at hu) z hz)
    ⟨z0, hz0⟩ (by rw [rp]; norm_num) big
  have dq : dl G 14 q = 0 := by
    by_contra h
    have := iso q h z0 hz0
    rw [hqu z0 hz0] at this
    norm_num at this
  have ne : p ≠ q := by
    intro h
    rw [← h] at hq
    simp [tdef, ar_self, ab_self] at hq
  have up := univ_pair G ne hpu hqu
  rw [t9, dp, dq] at up
  have := ar_nonneg' G p q
  linarith

/-- The indicator of a *leaf*: a vertex of degree `13` with exactly one neighbour of degree `13`. -/
def leafI (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (u : Fin Cell.N) : ℤ :=
  if dl G 14 u = -1 ∧ nbC G u (-1) = 1 then 1 else 0

/-- `13^4 14^27`. -/
theorem no218 : NoHist vals [0, 0, 0, 4, 27, 0, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = -4 := by rw [sgm_hist G _ hcount hdeg]; decide
  have hQ : Qs G = 4 := by rw [Qs_hist G _ hcount hdeg]; decide
  have cm : clsN G (-1) = 4 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c2 : clsN G (-2) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  have cp : clsN G 1 = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c0 : clsN G 0 = 27 := by rw [clsN_hist G _ hcount hdeg]; decide
  have hw2 : ∀ u, dl G 14 u = -1 ∨ dl G 14 u = 0 := by
    intro u
    obtain ⟨h1, h2⟩ := hw u
    have a1 : dl G 14 u ≠ -2 := fun h => by
      have := clsN_pos G h
      rw [c2] at this
      norm_num at this
    have a2 : dl G 14 u ≠ 1 := fun h => by
      have := clsN_pos G h
      rw [cp] at this
      norm_num at this
    omega
  -- row deficits
  have rL : ∀ u, dl G 14 u = -1 → rhoAct G u = 2 * nbC G u (-1) - 1 := by
    intro u hu
    have r := rho5 G u
    rw [nbS_eq G hw, nbC_zero G c2, nbC_zero G cp, hu, hs] at r
    linarith
  have rH : ∀ u, dl G 14 u = 0 → rhoAct G u = 2 * nbC G u (-1) - 2 := by
    intro u hu
    have r := rho5 G u
    rw [nbS_eq G hw, nbC_zero G c2, nbC_zero G cp, hu, hs] at r
    linarith
  have aL : ∀ u, dl G 14 u = -1 → 1 ≤ nbC G u (-1) := by
    intro u hu
    have h1 := rL u hu
    have h2 := rhoAct_nonneg G red blue u
    omega
  obtain ⟨z0, hz0⟩ := exists_tight G red blue hw (by rw [hQ]; norm_num)
  by_cases h10 : 10 ≤ #(tightSet G)
  · exact near_false G red blue (-4) 4 hs hQ h10 (by decide)
  have t9 : (#(tightSet G) : ℤ) ≤ 9 := by omega
  -- the count of the row deficits
  have exnn : ∀ u ∈ (univ : Finset (Fin Cell.N)), 0 ≤ rhoAct G u -
      (2 * (if dl G 14 u = -1 then nbC G u (-1) else 0) - (if dl G 14 u = -1 then 1 else 0) +
        2 * (if dl G 14 u = 0 then 1 else 0) - 2 * (if Tight G 14 u then 1 else 0)) := by
    intro u _
    rcases hw2 u with h | h
    · have nt : ¬ Tight G 14 u := fun ht => by
        have : dl G 14 u = 0 := by simp [dl, ht.1]
        rw [h] at this
        norm_num at this
      simp only [h, nt, ite_true, ite_false]
      rw [rL u h]
      norm_num
    · by_cases ht : Tight G 14 u
      · simp only [h, ht, ite_true]
        rw [ht.2]
        norm_num
      · have := rho_ge_two G red blue h ht
        simp only [h, ht, ite_true, ite_false]
        norm_num
        linarith
  have extot : ∑ u, (rhoAct G u -
      (2 * (if dl G 14 u = -1 then nbC G u (-1) else 0) - (if dl G 14 u = -1 then 1 else 0) +
        2 * (if dl G 14 u = 0 then 1 else 0) - 2 * (if Tight G 14 u then 1 else 0))) =
      2 * (#(tightSet G) : ℤ) - 2 * (∑ u, (if dl G 14 u = -1 then nbC G u (-1) else 0)) - 4 := by
    have rt := rho_total G
    have e1 : ∑ u, (if dl G 14 u = -1 then (1 : ℤ) else 0) = 4 := cm
    have e0 : ∑ u, (if dl G 14 u = 0 then (1 : ℤ) else 0) = 27 := c0
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, e1, e0, ← tight_count, rt, hs, hQ]
    ring
  generalize hSL : (∑ u, (if dl G 14 u = -1 then nbC G u (-1) else 0)) = SL at extot
  have ex0 := sum_nonneg exnn
  -- the sum of the internal degrees of the four vertices of degree 13 is six
  have dz0 : dl G 14 z0 = 0 := by simp [dl, hz0.1]
  have az0 : nbC G z0 (-1) = 1 := by
    have := rH z0 dz0
    rw [hz0.2] at this
    linarith
  obtain ⟨x0, -, hx0⟩ := exists_pos_of_sum_pos univ
    (fun x => ar G z0 x * (if dl G 14 x = -1 then (1 : ℤ) else 0))
    (by have := az0; rw [nbC] at this; rw [this]; norm_num)
  have dx0 : dl G 14 x0 = -1 := by
    by_contra h; simp [h] at hx0
  have ax0 : ar G z0 x0 = 1 := by
    rcases ar_zero_or_one G z0 x0 with a | a
    · simp [a] at hx0
    · exact a
  have a2 : 2 ≤ nbC G x0 (-1) := by
    have c := C5 G red blue hz0 x0
    rw [dx0, ax0, rL x0 dx0] at c
    have := nbD_nonneg G red blue z0 x0
    linarith
  have S5 : 5 ≤ SL := by
    have h := single_le_sum (f := fun u => if dl G 14 u = -1 then nbC G u (-1) - 1 else 0)
      (fun u _ => by
        split_ifs with h
        · have := aL u h
          linarith
        · exact le_rfl) (mem_univ x0)
    simp only [dx0, ite_true] at h
    have e : ∑ u, (if dl G 14 u = -1 then nbC G u (-1) - 1 else 0) = SL - 4 := by
      rw [← cm, clsN, ← hSL, ← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      split_ifs <;> ring
    linarith
  have Sev : Even SL := by
    have h := even_sum_symm univ
      (fun u w => (if dl G 14 u = -1 then (1 : ℤ) else 0) * (ar G u w * (if dl G 14 w = -1 then 1 else 0)))
      (fun u w => by rw [ar_symm G u w]; ring) (fun u => by simp [ar_self])
    have e : SL = ∑ u, ∑ w,
        (if dl G 14 u = -1 then (1 : ℤ) else 0) * (ar G u w * (if dl G 14 w = -1 then 1 else 0)) := by
      rw [← hSL]
      apply sum_congr rfl
      intro u _
      rw [← mul_sum]
      unfold nbC
      split_ifs <;> simp
    rw [e]
    exact h
  have S6 : SL = 6 := by
    obtain ⟨k, hk⟩ := Sev
    omega
  subst S6
  have t8 : 8 ≤ (#(tightSet G) : ℤ) := by linarith
  have exle : ∀ p, dl G 14 p = 0 → ¬ Tight G 14 p → rhoAct G p ≤ 2 * (#(tightSet G) : ℤ) - 14 := by
    intro p dp ntp
    have h := single_le_sum exnn (mem_univ p)
    rw [extot] at h
    have d1 : dl G 14 p ≠ -1 := by rw [dp]; norm_num
    simp only [dp, ntp, ite_true, ite_false] at h
    norm_num at h
    linarith
  -- leaves
  have leaf : ∀ x, leafI G x = 1 →
      ∃ p, tdef G x p = 1 ∧ Univ G p ∧ ∀ z, Tight G 14 z → ar G z x = 0 := by
    intro x hx
    have hx' : dl G 14 x = -1 ∧ nbC G x (-1) = 1 := by
      by_contra h; simp [leafI, h] at hx
    obtain ⟨p, h1, -, h3, h4⟩ := leaf_univ G red blue hx'.1 (by rw [rL x hx'.1, hx'.2]; norm_num)
    exact ⟨p, h1, h3, h4⟩
  have l01 : ∀ u, leafI G u = 0 ∨ leafI G u = 1 := by
    intro u; unfold leafI; split_ifs <;> simp
  have lam : 2 ≤ ∑ u, leafI G u := by
    have h : ∀ u ∈ (univ : Finset (Fin Cell.N)),
        0 ≤ (if dl G 14 u = -1 then nbC G u (-1) - 2 else 0) + leafI G u := by
      intro u _
      unfold leafI
      by_cases h : dl G 14 u = -1
      · have := aL u h
        by_cases h1 : nbC G u (-1) = 1
        · simp [h, h1]
        · simp only [h, h1, and_false, ite_true, ite_false]
          omega
      · simp [h]
    have s := sum_nonneg h
    have e : ∑ u, (if dl G 14 u = -1 then nbC G u (-1) - 2 else 0) = 6 - 2 * 4 := by
      rw [← cm, clsN, ← hSL, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      split_ifs <;> ring
    rw [sum_add_distrib, e] at s
    linarith
  -- the deficiency neighbour of a leaf has degree 13
  have pL : ∀ x p, leafI G x = 1 → tdef G x p = 1 → Univ G p → dl G 14 p = -1 := by
    intro x p hx hxp hpu
    rcases hw2 p with h | dp
    · exact h
    exfalso
    have ntp := hpu.not_tight
    have r2 := rho_ge_two G red blue dp ntp
    have rle := exle p dp ntp
    have tnn : ∀ u ∈ (univ : Finset (Fin Cell.N)), 0 ≤ leafI G u * tdef G p u := fun u _ =>
      mul_nonneg (by rcases l01 u with h | h <;> simp [h]) (tdef_nonneg G red blue p u)
    have big : rhoAct G p ≤ 2 * ∑ u, leafI G u * tdef G p u := by
      by_cases e8 : (#(tightSet G) : ℤ) = 8
      · have h := single_le_sum tnn (mem_univ x)
        rw [hx, tdef_symm' G p x, hxp] at h
        rw [e8] at rle
        linarith
      · have e9 : (#(tightSet G) : ℤ) = 9 := by omega
        have all : ∀ u, leafI G u * tdef G p u = leafI G u := by
          intro u
          rcases l01 u with hu | hu
          · rw [hu, zero_mul]
          · obtain ⟨q, hq1, hqu, -⟩ := leaf u hu
            have qp : q = p := by
              by_contra ne
              have up := univ_pair G ne hqu hpu
              have h1 := tdef_nonneg G red blue q p
              have h2 := ar_nonneg' G q p
              rw [e9, dp] at up
              rcases hw2 q with dq | dq <;> rw [dq] at up <;> linarith
            rw [qp] at hq1
            rw [hu, tdef_symm' G p u, hq1]
            norm_num
        rw [sum_congr rfl (fun u _ => all u)]
        rw [e9] at rle
        linarith
    obtain ⟨q, hq, -, hqu⟩ := half_univ G red blue dp (leafI G) l01
      (fun u hu z hz => by
        obtain ⟨_, _, _, iso⟩ := leaf u hu
        exact iso z hz) ⟨z0, hz0⟩ (by linarith) big
    have ne : p ≠ q := by
      intro h
      rw [← h] at hq
      simp [tdef, ar_self, ab_self] at hq
    have up := univ_pair G ne hpu hqu
    have h2 := ar_nonneg' G p q
    rw [dp] at up
    rcases hw2 q with dq | dq <;> rw [dq] at up <;> linarith
  -- a leaf x1 and the universal vertex w of degree 13
  obtain ⟨x1, -, hx1⟩ := exists_pos_of_sum_pos univ (leafI G) (by linarith)
  have lx1 : leafI G x1 = 1 := by
    rcases l01 x1 with h | h
    · rw [h] at hx1; norm_num at hx1
    · exact h
  obtain ⟨w, hw1, hwu, -⟩ := leaf x1 lx1
  have dw : dl G 14 w = -1 := pL x1 w lx1 hw1 hwu
  have aw : 2 ≤ nbC G w (-1) := by
    have h1 := aL w dw
    by_contra h
    have a1 : nbC G w (-1) = 1 := by omega
    obtain ⟨_, _, _, iso⟩ := leaf w (by simp [leafI, dw, a1])
    have := iso z0 hz0
    rw [hwu z0 hz0] at this
    norm_num at this
  have degw : nbC G w 0 = 13 - nbC G w (-1) := by
    have tw := nbC_total G hw w
    rw [nbC_zero G c2, nbC_zero G cp] at tw
    have : degR G w = 13 := by
      have := dw
      rw [dl] at this
      linarith
    linarith
  have allw : ∀ y, leafI G y = 1 →
      ar G y w = 1 ∧ (#(tightSet G) : ℤ) = 8 ∧ nbC G w (-1) = 2 := by
    intro y hy
    have hy' : dl G 14 y = -1 ∧ nbC G y (-1) = 1 := by
      by_contra h; simp [leafI, h] at hy
    obtain ⟨q, hq1, hqu, iso⟩ := leaf y hy
    have qw : q = w := by
      by_contra ne
      have up := univ_pair G ne hqu hwu
      have h1 := tdef_nonneg G red blue q w
      have h2 := ar_nonneg' G q w
      rw [dw] at up
      rcases hw2 q with dq | dq <;> rw [dq] at up <;> linarith
    rw [qw] at hq1
    have lb := leaf_bound G hw2 hy'.1 dw hq1 hwu iso
    rw [hy'.2, degw] at lb
    have := ar_le_one G y w
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨-, e8, aw2⟩ := allw x1 lx1
  -- the neighbours of w of degree 13 are exactly the two leaves
  have lwn : ∀ u ∈ (univ : Finset (Fin Cell.N)),
      0 ≤ ar G w u * (if dl G 14 u = -1 then 1 else 0) - leafI G u := by
    intro u _
    rcases l01 u with h | h
    · rw [h, sub_zero]
      exact mul_nonneg (ar_nonneg' G w u) (by split_ifs <;> norm_num)
    · have hu' : dl G 14 u = -1 := by
        by_contra h'; simp [leafI, h'] at h
      rw [h, ar_symm G w u, (allw u h).1]
      simp [hu']
  have lws := sum_nonneg lwn
  rw [sum_sub_distrib] at lws
  have nbw : ∑ u, ar G w u * (if dl G 14 u = -1 then (1 : ℤ) else 0) = 2 := aw2
  have lam2 : ∑ u, leafI G u = 2 := by linarith
  have wn : ∀ u, dl G 14 u = -1 → leafI G u = 0 → ar G w u = 0 := by
    intro u hu hl
    have z : ∑ u, (ar G w u * (if dl G 14 u = -1 then 1 else 0) - leafI G u) = 0 := by
      rw [sum_sub_distrib, nbw, lam2]; norm_num
    have := (sum_eq_zero_iff_of_nonneg lwn).mp z u (mem_univ u)
    rw [hl] at this
    simpa [hu] using this
  have lw0 : leafI G w = 0 := by
    have : nbC G w (-1) ≠ 1 := by omega
    simp [leafI, this]
  -- the fourth vertex n of degree 13
  have npos : 0 < ∑ u, ((if dl G 14 u = -1 then (1 : ℤ) else 0) - leafI G u - (if u = w then 1 else 0)) := by
    have e1 : ∑ u, (if dl G 14 u = -1 then (1 : ℤ) else 0) = 4 := cm
    have e2 : ∑ u, (if u = w then (1 : ℤ) else 0) = 1 := by simp
    rw [sum_sub_distrib, sum_sub_distrib, e1, lam2, e2]
    norm_num
  obtain ⟨n, -, hn⟩ := exists_pos_of_sum_pos _ _ npos
  have dn : dl G 14 n = -1 := by
    by_contra h
    simp only [h, ite_false] at hn
    rcases l01 n with h1 | h1 <;> rw [h1] at hn <;> split_ifs at hn <;> norm_num at hn
  have ln : leafI G n = 0 := by
    rcases l01 n with h1 | h1
    · exact h1
    · rw [h1] at hn
      simp only [dn, ite_true] at hn
      split_ifs at hn <;> norm_num at hn
  have nw : n ≠ w := by
    intro h
    rw [h] at hn
    simp [dw, lw0] at hn
  -- n has no neighbour of degree 13
  have term : ∀ v, ar G n v * (if dl G 14 v = -1 then 1 else 0) ≤
      (if dl G 14 v = -1 then (1 : ℤ) else 0) - leafI G v - (if v = w then 1 else 0) - (if v = n then 1 else 0) := by
    intro v
    have h1 := ar_le_one G n v
    have h2 := ar_nonneg' G n v
    by_cases dv : dl G 14 v = -1
    · by_cases vw : v = w
      · subst vw
        have : ar G n v = 0 := by rw [ar_symm]; exact wn n dn ln
        simp [dv, lw0, this, nw.symm]
      · by_cases vn : v = n
        · subst vn
          simp [dv, ln, vw, ar_self]
        · rcases l01 v with lv | lv
          · simp only [dv, lv, vw, vn, ite_true, ite_false]
            linarith
          · -- v is a leaf: its only neighbour of degree 13 is w
            have hv' : nbC G v (-1) = 1 := by
              by_contra h; simp [leafI, h] at lv
            have avw := (allw v lv).1
            have two : ar G v w * (if dl G 14 w = -1 then (1 : ℤ) else 0) +
                ar G v n * (if dl G 14 n = -1 then (1 : ℤ) else 0) ≤ nbC G v (-1) := by
              rw [nbC, ← add_sum_erase univ _ (mem_univ w)]
              have := single_le_sum (s := univ.erase w)
                (f := fun x => ar G v x * (if dl G 14 x = -1 then (1 : ℤ) else 0))
                (fun x _ => mul_nonneg (ar_nonneg' G v x) (by split_ifs <;> norm_num))
                (mem_erase.mpr ⟨nw, mem_univ n⟩)
              linarith
            rw [hv', avw, dw, dn] at two
            have : ar G n v = 0 := by
              rw [ar_symm]
              have := ar_nonneg' G v n
              simp only [ite_true, mul_one] at two
              linarith
            simp [dv, lv, vw, vn, this]
    · have vw : v ≠ w := fun h => dv (by rw [h]; exact dw)
      have vn : v ≠ n := fun h => dv (by rw [h]; exact dn)
      have lv : leafI G v = 0 := by simp [leafI, dv]
      simp [dv, lv, vw, vn]
  have s := sum_le_sum (fun v (_ : v ∈ univ) => term v)
  have e1 : ∑ u, (if dl G 14 u = -1 then (1 : ℤ) else 0) = 4 := cm
  have e2 : ∑ u, (if u = w then (1 : ℤ) else 0) = 1 := by simp
  have e3 : ∑ u, (if u = n then (1 : ℤ) else 0) = 1 := by simp
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, e1, lam2, e2, e3] at s
  have an := aL n dn
  rw [nbC] at an
  linarith

/-- `13^2 14^29`. -/
theorem no160 : NoHist vals [0, 0, 0, 2, 29, 0, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hw := window G _ hcount hdeg rfl rfl rfl rfl rfl
  have hs : sgm G 14 = -2 := by rw [sgm_hist G _ hcount hdeg]; decide
  have hQ : Qs G = 2 := by rw [Qs_hist G _ hcount hdeg]; decide
  have cm : clsN G (-1) = 2 := by rw [clsN_hist G _ hcount hdeg]; decide
  have c2 : clsN G (-2) = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  have cp : clsN G 1 = 0 := by rw [clsN_hist G _ hcount hdeg]; decide
  have hw2 : ∀ u, dl G 14 u = -1 ∨ dl G 14 u = 0 := by
    intro u
    obtain ⟨h1, h2⟩ := hw u
    have a1 : dl G 14 u ≠ -2 := fun h => by
      have := clsN_pos G h
      rw [c2] at this
      norm_num at this
    have a2 : dl G 14 u ≠ 1 := fun h => by
      have := clsN_pos G h
      rw [cp] at this
      norm_num at this
    omega
  have rL : ∀ u, dl G 14 u = -1 → rhoAct G u = 2 * nbC G u (-1) + 1 := by
    intro u hu
    have r := rho5 G u
    rw [nbS_eq G hw, nbC_zero G c2, nbC_zero G cp, hu, hs] at r
    linarith
  have rH : ∀ u, dl G 14 u = 0 → rhoAct G u = 2 * nbC G u (-1) := by
    intro u hu
    have r := rho5 G u
    rw [nbS_eq G hw, nbC_zero G c2, nbC_zero G cp, hu, hs] at r
    linarith
  obtain ⟨z0, hz0⟩ := exists_tight G red blue hw (by rw [hQ]; norm_num)
  by_cases h10 : 10 ≤ #(tightSet G)
  · exact near_false G red blue (-2) 2 hs hQ h10 (by decide)
  -- the two vertices x, y of degree 13
  have e1 : ∑ u, (if dl G 14 u = -1 then (1 : ℤ) else 0) = 2 := cm
  obtain ⟨x, -, hxpos⟩ := exists_pos_of_sum_pos univ (fun u => if dl G 14 u = -1 then (1 : ℤ) else 0)
    (by rw [e1]; norm_num)
  have hx : dl G 14 x = -1 := by
    by_contra h; simp [h] at hxpos
  obtain ⟨y, -, hypos⟩ := exists_pos_of_sum_pos univ
    (fun u => (if dl G 14 u = -1 then (1 : ℤ) else 0) - (if u = x then 1 else 0))
    (by rw [sum_sub_distrib, e1]; simp)
  have hy : dl G 14 y = -1 := by
    by_contra h
    simp only [h, ite_false] at hypos
    split_ifs at hypos <;> norm_num at hypos
  have yx : y ≠ x := by
    intro h
    rw [h] at hypos
    simp [hx] at hypos
  have ind : ∀ u, (if dl G 14 u = -1 then (1 : ℤ) else 0) = (if u = x then 1 else 0) + (if u = y then 1 else 0) := by
    have nn : ∀ u ∈ (univ : Finset (Fin Cell.N)),
        0 ≤ (if dl G 14 u = -1 then (1 : ℤ) else 0) - (if u = x then 1 else 0) - (if u = y then 1 else 0) := by
      intro u _
      by_cases ux : u = x
      · rw [ux]; simp [hx, yx.symm]
      · by_cases uy : u = y
        · rw [uy]; simp [hy, yx]
        · simp only [ux, uy, ite_false, sub_zero]
          split_ifs <;> norm_num
    have z : ∑ u, ((if dl G 14 u = -1 then (1 : ℤ) else 0) - (if u = x then 1 else 0) -
        (if u = y then 1 else 0)) = 0 := by
      rw [sum_sub_distrib, sum_sub_distrib, e1]; simp
    intro u
    have := (sum_eq_zero_iff_of_nonneg nn).mp z u (mem_univ u)
    linarith
  have d0 : ∀ u, u ≠ x → u ≠ y → dl G 14 u = 0 := by
    intro u ux uy
    rcases hw2 u with h | h
    · have := ind u
      simp [h, ux, uy] at this
    · exact h
  have aeq : ∀ v, nbC G v (-1) = ar G v x + ar G v y := by
    intro v
    unfold nbC
    simp only [ind, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have sI : ∀ p, ∑ u, (if dl G 14 u = -1 then (1 : ℤ) else 0) * tdef G p u = tdef G p x + tdef G p y := by
    intro p
    simp only [ind, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have i01 : ∀ u, (if dl G 14 u = -1 then (1 : ℤ) else 0) = 0 ∨ (if dl G 14 u = -1 then (1 : ℤ) else 0) = 1 := by
    intro u; split_ifs <;> simp
  have eyx : ar G y x = ar G x y := ar_symm G y x
  have txx : tdef G x x = 0 := by simp [tdef, ar_self, ab_self]
  have tyy : tdef G y y = 0 := by simp [tdef, ar_self, ab_self]
  have tyx : tdef G y x = tdef G x y := tdef_symm' G y x
  -- tight vertices
  have tiff : ∀ v, Tight G 14 v ↔ (v ≠ x ∧ v ≠ y ∧ ar G v x = 0 ∧ ar G v y = 0) := by
    intro v
    constructor
    · intro tv
      have dv : dl G 14 v = 0 := by simp [dl, tv.1]
      have vx : v ≠ x := by
        intro h; rw [h, hx] at dv; norm_num at dv
      have vy : v ≠ y := by
        intro h; rw [h, hy] at dv; norm_num at dv
      have r := rH v dv
      rw [tv.2, aeq] at r
      have h1 := ar_nonneg' G v x
      have h2 := ar_nonneg' G v y
      exact ⟨vx, vy, by linarith, by linarith⟩
    · rintro ⟨vx, vy, a, b⟩
      have dv := d0 v vx vy
      have r := rH v dv
      rw [aeq, a, b] at r
      refine ⟨?_, by linarith⟩
      have := dv
      rw [dl] at this
      linarith
  have iso : ∀ z, Tight G 14 z → ar G z x = 0 ∧ ar G z y = 0 := fun z hz =>
    ⟨((tiff z).mp hz).2.2.1, ((tiff z).mp hz).2.2.2⟩
  have isoI : ∀ u, (if dl G 14 u = -1 then (1 : ℤ) else 0) = 1 → ∀ z, Tight G 14 z → ar G z u = 0 := by
    intro u hu z hz
    by_cases ux : u = x
    · rw [ux]; exact (iso z hz).1
    · by_cases uy : u = y
      · rw [uy]; exact (iso z hz).2
      · have := d0 u ux uy
        simp [this] at hu
  have ntx : ¬ Tight G 14 x := fun h => ((tiff x).mp h).1 rfl
  have nty : ¬ Tight G 14 y := fun h => ((tiff y).mp h).2.1 rfl
  have degx : degR G x = 13 := by
    have := hx
    rw [dl] at this
    linarith
  have degy : degR G y = 13 := by
    have := hy
    rw [dl] at this
    linarith
  have ceq := cRR_eq G yx.symm
  rw [hx, hy] at ceq
  -- the number of tight vertices
  have tcount : (#(tightSet G) : ℤ) = 9 - tdef G x y := by
    have tw : ∀ v, (if Tight G 14 v then (1 : ℤ) else 0) = (1 - ar G v x) * (1 - ar G v y) -
        (if v = x then 1 - ar G x y else 0) - (if v = y then 1 - ar G x y else 0) := by
      intro v
      by_cases vx : v = x
      · rw [vx]
        simp [ntx, ar_self, yx.symm]
      · by_cases vy : v = y
        · rw [vy]
          simp [nty, ar_self, yx, eyx]
        · have t := tiff v
          simp only [vx, vy, ite_false, sub_zero]
          rcases ar_zero_or_one G v x with a | a <;> rcases ar_zero_or_one G v y with b | b <;>
            simp [t, vx, vy, a, b]
    have s1 : ∑ v, (1 - ar G v x) * (1 - ar G v y) = 31 - degR G x - degR G y + cRR G x y := by
      have : ∀ v, (1 - ar G v x) * (1 - ar G v y) = 1 - ar G x v - ar G y v + ar G x v * ar G y v := by
        intro v
        rw [ar_symm G v x, ar_symm G v y]
        ring
      simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      have cn := cardN
      rw [cn]
      rfl
    rw [tight_count, sum_congr rfl (fun v _ => tw v), sum_sub_distrib, sum_sub_distrib, s1, degx, degy, ceq]
    simp
    ring
  have Dnn := tdef_nonneg G red blue x y
  have hCnn : ∀ v, 0 ≤ ∑ w, ar G v w * (ar G w x * ar G w y) := fun v =>
    sum_nonneg (fun w _ => mul_nonneg (ar_nonneg' G v w) (mul_nonneg (ar_nonneg' G w x) (ar_nonneg' G w y)))
  rcases ar_zero_or_one G x y with e0 | e1'
  · -- x and y are not adjacent
    have rx : rhoAct G x = 1 := by rw [rL x hx, aeq, ar_self, e0]; norm_num
    have ry : rhoAct G y = 1 := by rw [rL y hy, aeq, ar_self, eyx, e0]; norm_num
    obtain ⟨p, hp1, hp0, hpu, -⟩ := leaf_univ G red blue hx rx
    have py : p ≠ y := by
      intro h
      have := hpu z0 hz0
      rw [h, (iso z0 hz0).2] at this
      norm_num at this
    have px : p ≠ x := by
      intro h
      rw [h, txx] at hp1
      norm_num at hp1
    have Dxy : tdef G x y = 0 := hp0 y py.symm
    have t9 : (#(tightSet G) : ℤ) = 9 := by rw [tcount, Dxy]; norm_num
    have dp := d0 p px py
    obtain ⟨q, hq1, -, hqu, -⟩ := leaf_univ G red blue hy ry
    have qp : q = p := by
      by_contra ne
      have up := univ_pair G ne hqu hpu
      have h1 := tdef_nonneg G red blue q p
      have h2 := ar_nonneg' G q p
      rw [t9, dp] at up
      rcases hw2 q with dq | dq <;> rw [dq] at up <;> linarith
    rw [qp] at hq1
    have rp := rH p dp
    rw [aeq] at rp
    have r2 := rho_ge_two G red blue dp hpu.not_tight
    have h3 := ar_le_one G p x
    have h4 := ar_le_one G p y
    obtain ⟨q', hq', -, hqu'⟩ := half_univ G red blue dp (fun u => if dl G 14 u = -1 then (1 : ℤ) else 0)
      i01 isoI ⟨z0, hz0⟩ (by linarith) (by
        rw [sI, tdef_symm' G p x, tdef_symm' G p y, hp1, hq1]
        linarith)
    have ne : p ≠ q' := by
      intro h
      rw [← h] at hq'
      simp [tdef, ar_self, ab_self] at hq'
    have up := univ_pair G ne hpu hqu'
    have h2 := ar_nonneg' G p q'
    rw [t9, dp] at up
    rcases hw2 q' with dq | dq <;> rw [dq] at up <;> linarith
  · -- x and y are adjacent
    have rx : rhoAct G x = 3 := by rw [rL x hx, aeq, ar_self, e1']; norm_num
    have ry : rhoAct G y = 3 := by rw [rL y hy, aeq, ar_self, eyx, e1']; norm_num
    rw [e1'] at ceq
    -- the pair deficit of x, y is at most 1
    have D1 : tdef G x y ≤ 1 := by
      have c := C5 G red blue hz0 x
      rw [hx, rx, (iso z0 hz0).1] at c
      have b : ∑ u, ar G z0 u * tdef G u x ≤ ∑ u, (tdef G x u - (if u = y then tdef G x y else 0)) := by
        apply sum_le_sum
        intro u _
        have h1 := ar_le_one G z0 u
        have h2 := ar_nonneg' G z0 u
        have h3 := tdef_nonneg G red blue x u
        rw [tdef_symm' G u x]
        by_cases uy : u = y
        · rw [uy, (iso z0 hz0).2]; simp
        · simp only [uy, ite_false, sub_zero]
          nlinarith
      rw [sum_sub_distrib] at b
      have e : ∑ u, (if u = y then tdef G x y else 0) = tdef G x y := by simp
      have r : ∑ u, tdef G x u = 3 := rx
      rw [e, r] at b
      linarith
    -- every vertex sees x or y, a tight vertex, or a common neighbour of x and y
    have pw : ∀ w, ar G x w + ar G y w = 1 - (if Tight G 14 w then (1 : ℤ) else 0) + ar G w x * ar G w y := by
      intro w
      by_cases wx : w = x
      · rw [wx]
        simp [ntx, ar_self, eyx, e1']
      · by_cases wy : w = y
        · rw [wy]
          simp [nty, ar_self, e1']
        · have t := tiff w
          rw [ar_symm G x w, ar_symm G y w]
          rcases ar_zero_or_one G w x with a | a <;> rcases ar_zero_or_one G w y with b | b <;>
            simp [t, wx, wy, a, b]
    have hZid : ∀ v, v ≠ x → v ≠ y → ∑ z, (if Tight G 14 z then (1 : ℤ) else 0) * ar G v z =
        3 * (ar G v x + ar G v y) + (tdef G v x + tdef G v y) + ∑ w, ar G v w * (ar G w x * ar G w y) := by
      intro v vx vy
      have cvx := cRR_eq G vx
      have cvy := cRR_eq G vy
      have dv := d0 v vx vy
      rw [dv, hx] at cvx
      rw [dv, hy] at cvy
      have dg : ∑ w, ar G v w = 14 := by
        have := dv
        rw [dl, degR] at this
        linarith
      have key : cRR G v x + cRR G v y = ∑ w, ar G v w -
          ∑ z, (if Tight G 14 z then (1 : ℤ) else 0) * ar G v z + ∑ w, ar G v w * (ar G w x * ar G w y) := by
        unfold cRR
        rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro w _
        linear_combination (ar G v w) * pw w
      rw [dg] at key
      linarith
    have dle : ∀ v, dl G 14 v = 0 → tdef G v x + tdef G v y ≤ ar G v x + ar G v y := by
      intro v dv
      have c := C5 G red blue hz0 v
      rw [dv, rH v dv, aeq] at c
      have b : ∑ u, ar G z0 u * tdef G u v ≤
          ∑ u, (tdef G v u - (if u = x then tdef G v x else 0) - (if u = y then tdef G v y else 0)) := by
        apply sum_le_sum
        intro u _
        have h1 := ar_le_one G z0 u
        have h2 := ar_nonneg' G z0 u
        have h3 := tdef_nonneg G red blue v u
        rw [tdef_symm' G u v]
        by_cases ux : u = x
        · rw [ux, (iso z0 hz0).1]; simp [yx.symm]
        · by_cases uy : u = y
          · rw [uy, (iso z0 hz0).2]; simp [yx]
          · simp only [ux, uy, ite_false, sub_zero]
            nlinarith
      rw [sum_sub_distrib, sum_sub_distrib] at b
      have ex : ∑ u, (if u = x then tdef G v x else 0) = tdef G v x := by simp
      have ey : ∑ u, (if u = y then tdef G v y else 0) = tdef G v y := by simp
      have r : ∑ u, tdef G v u = 2 * (ar G v x + ar G v y) := by
        have := rH v dv
        rw [aeq] at this
        exact this
      rw [ex, ey, r] at b
      linarith
    -- there is no universal vertex
    have noU : ∀ p, ¬ Univ G p := by
      intro p hpu
      have ntp := hpu.not_tight
      have px : p ≠ x := by
        intro h
        have := hpu z0 hz0
        rw [h, (iso z0 hz0).1] at this
        norm_num at this
      have py : p ≠ y := by
        intro h
        have := hpu z0 hz0
        rw [h, (iso z0 hz0).2] at this
        norm_num at this
      have dp := d0 p px py
      have hz := hZid p px py
      have hZt : ∑ z, (if Tight G 14 z then (1 : ℤ) else 0) * ar G p z = (#(tightSet G) : ℤ) := by
        rw [tight_count]
        apply sum_congr rfl
        intro z _
        split_ifs with h
        · rw [ar_symm, hpu z h]; ring
        · ring
      have hCle : ∑ w, ar G p w * (ar G w x * ar G w y) ≤ cRR G x y := by
        unfold cRR
        apply sum_le_sum
        intro w _
        rw [ar_symm G x w, ar_symm G y w]
        have h1 := ar_le_one G p w
        have h2 := mul_nonneg (ar_nonneg' G w x) (ar_nonneg' G w y)
        nlinarith
      have dl' := dle p dp
      have r2 := rho_ge_two G red blue dp ntp
      have rp := rH p dp
      rw [aeq] at rp
      have n1 := tdef_nonneg G red blue p x
      have n2 := tdef_nonneg G red blue p y
      have hC := hCnn p
      rw [hZt, tcount] at hz
      rcases ar_zero_or_one G p x with a | a <;> rcases ar_zero_or_one G p y with b | b <;>
        rw [a, b] at hz dl' rp
      · linarith
      · linarith
      · linarith
      · -- p is adjacent to x and y; it has no neighbour adjacent to both
        have hC0 : ∑ w, ar G p w * (ar G w x * ar G w y) = 0 := by
          by_contra hne
          have pos : 0 < ∑ w, ar G p w * (ar G w x * ar G w y) := lt_of_le_of_ne hC (Ne.symm hne)
          obtain ⟨w, -, hwpos⟩ := exists_pos_of_sum_pos _ _ pos
          have apw : ar G p w = 1 := by
            rcases ar_zero_or_one G p w with h | h
            · simp [h] at hwpos
            · exact h
          have awx : ar G w x = 1 := by
            rcases ar_zero_or_one G w x with h | h
            · simp [h] at hwpos
            · exact h
          have awy : ar G w y = 1 := by
            rcases ar_zero_or_one G w y with h | h
            · simp [h] at hwpos
            · exact h
          have wx : w ≠ x := by
            intro h; rw [h, ar_self] at awx; norm_num at awx
          have wy : w ≠ y := by
            intro h; rw [h, ar_self] at awy; norm_num at awy
          have pw' : p ≠ w := by
            intro h; rw [h, ar_self] at apw; norm_num at apw
          have hzw := hZid w wx wy
          have cge : ∑ z, (if Tight G 14 z then (1 : ℤ) else 0) * ar G w z ≤ cRR G p w := by
            unfold cRR
            apply sum_le_sum
            intro z _
            split_ifs with h
            · rw [ar_symm G p z, hpu z h]
            · rw [zero_mul]
              exact mul_nonneg (ar_nonneg' G p z) (ar_nonneg' G w z)
          have cpw := cRR_eq G pw'
          rw [dp, d0 w wx wy, apw] at cpw
          have m1 := tdef_nonneg G red blue p w
          have m2 := tdef_nonneg G red blue w x
          have m3 := tdef_nonneg G red blue w y
          have m4 := hCnn w
          rw [awx, awy] at hzw
          linarith
        rw [hC0] at hz
        obtain ⟨q, hq, -, hqu⟩ := half_univ G red blue dp (fun u => if dl G 14 u = -1 then (1 : ℤ) else 0)
          i01 isoI ⟨z0, hz0⟩ (by linarith) (by rw [sI]; linarith)
        have ne : p ≠ q := by
          intro h
          rw [← h] at hq
          simp [tdef, ar_self, ab_self] at hq
        have up := univ_pair G ne hpu hqu
        have h2 := ar_nonneg' G p q
        rw [tcount, dp] at up
        rcases hw2 q with dq | dq <;> rw [dq] at up <;> linarith
    -- hence the deficits towards x and y are small
    have dstrict : ∀ v, dl G 14 v = 0 → tdef G v x + tdef G v y ≤ ar G v x * ar G v y := by
      intro v dv
      have h1 := dle v dv
      have n1 := tdef_nonneg G red blue v x
      have n2 := tdef_nonneg G red blue v y
      by_contra hlt
      have both : tdef G v x + tdef G v y = ar G v x + ar G v y ∧ 0 < ar G v x + ar G v y := by
        rcases ar_zero_or_one G v x with a | a <;> rcases ar_zero_or_one G v y with b | b <;>
          rw [a, b] at h1 hlt ⊢ <;> constructor <;> omega
      have rv := rH v dv
      rw [aeq] at rv
      obtain ⟨q, -, -, hqu⟩ := half_univ G red blue dv (fun u => if dl G 14 u = -1 then (1 : ℤ) else 0)
        i01 isoI ⟨z0, hz0⟩ (by linarith) (by rw [sI]; linarith)
      exact noU q hqu
    have fin : ∀ v ∈ (univ : Finset (Fin Cell.N)),
        tdef G v x + tdef G v y - (if v = x then tdef G x y else 0) - (if v = y then tdef G x y else 0) ≤
          ar G v x * ar G v y := by
      intro v _
      by_cases vx : v = x
      · rw [vx]
        simp [txx, ar_self, yx.symm]
      · by_cases vy : v = y
        · rw [vy]
          simp [tyy, tyx, ar_self, yx]
        · simp only [vx, vy, ite_false, sub_zero]
          exact dstrict v (d0 v vx vy)
    have s := sum_le_sum fin
    have ex : ∑ u, (if u = x then tdef G x y else 0) = tdef G x y := by simp
    have ey : ∑ u, (if u = y then tdef G x y else 0) = tdef G x y := by simp
    have sx : ∑ v, tdef G v x = 3 := by
      rw [← rx, rhoAct]
      exact sum_congr rfl (fun v _ => tdef_symm' G v x)
    have sy : ∑ v, tdef G v y = 3 := by
      rw [← ry, rhoAct]
      exact sum_congr rfl (fun v _ => tdef_symm' G v y)
    have sc : ∑ v, ar G v x * ar G v y = cRR G x y := by
      unfold cRR
      exact sum_congr rfl (fun v _ => by rw [ar_symm G v x, ar_symm G v y])
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ex, ey, sx, sy, sc, ceq] at s
    linarith

end LeapsInBounds.Proofs.BookRamsey51031
