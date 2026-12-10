module

public import LeapsInBounds.Proofs.RectilinearCrossingKEdge
import Mathlib.Tactic

/-!
# Extended lower bound on rectilinear crossing numbers (Ábrego et al., 2007)

Formalizes Theorem 2 of Ábrego, Balogh, Fernández-Merchant, Leaños, and Salazar (2007),
*An extended lower bound on the number of (≤ k)-edges to generalized configurations of points
and the pseudolinear crossing number of K_n*:

For every `HalfPeriod n` and `2 * k + 2 < n`,
`N_{≤ k}(S) ≥ 3 * (k + 2).choose 2 + ∑ j ∈ range (k + 1), max 0 (3 * j + 3 - n)`,
and deduces the resulting lower bound `abflsBound n ≤ crossings p` for all `n`.
-/

namespace LeapsInBounds.Proofs.RectilinearCrossingKEdge.HalfPeriod

open RectilinearCrossing RectilinearCrossingKEdge Finset

/-! ## Section A: Basic operations on `HalfPeriod` (reversal, cyclic shift, element deletion) -/

/-- Number of `(≤ k)`-edges (0-indexed: columns `0..k` and `n-2-k..n-2`). -/
@[expose] public def Nle {n : ℕ} (S : HalfPeriod n) (k : ℕ) : ℕ :=
  ∑ c ∈ range (k + 1), (S.ch c + S.ch (n - 2 - c))

/-- Number of swaps in column `c` with step index `a ≤ t < b`. -/
@[expose] public def chIvl {n : ℕ} (S : HalfPeriod n) (a b c : ℕ) : ℕ :=
  (univ.filter (fun t : Fin S.N => a ≤ t.val ∧ t.val < b ∧ S.col t = c)).card

/-- Once two elements `a < b` are inverted (`pos t b < pos t a`), they remain inverted. -/
private theorem inv_preserved {n : ℕ} (S : HalfPeriod n) {a b : Fin n} (hab : a < b) :
    ∀ {s t : Fin (S.N + 1)}, s ≤ t →
      S.pos s b < S.pos s a → S.pos t b < S.pos t a := by
  suffices ∀ d : ℕ, ∀ s : Fin (S.N + 1), (hd : s.val + d ≤ S.N) →
      S.pos s b < S.pos s a → S.pos ⟨s.val + d, by omega⟩ b < S.pos ⟨s.val + d, by omega⟩ a by
    intro s t hst hinv
    have := this (t.val - s.val) s (by omega) hinv
    have heq : (⟨s.val + (t.val - s.val), by omega⟩ : Fin (S.N + 1)) = t := by ext; simp; omega
    rwa [heq] at this
  intro d
  induction d with
  | zero => intro s _ h; simpa using h
  | succ d ih =>
    intro s hd hinv
    have hprev := ih s (by omega) hinv
    let u : Fin S.N := ⟨s.val + d, by omega⟩
    have hcast : u.castSucc = ⟨s.val + d, by omega⟩ := rfl
    have hsucc : u.succ = ⟨s.val + (d + 1), by omega⟩ := by ext; simp [u]; omega
    rw [← hsucc, S.pos_step u, S.pos_step u]
    rw [← hcast] at hprev
    let c : Fin n := ⟨S.col u, by have := S.hcol u; omega⟩
    let c1 : Fin n := ⟨S.col u + 1, S.hcol u⟩
    have hstep_lt : S.perm u.castSucc c < S.perm u.castSucc c1 := (S.hstep u).1
    have hne_swap : ¬ (S.pos u.castSucc b = c ∧ S.pos u.castSucc a = c1) := by
      rintro ⟨hb, ha⟩
      have hpb : S.perm u.castSucc c = b := by rw [← hb, pos, Equiv.apply_symm_apply]
      have hpa : S.perm u.castSucc c1 = a := by rw [← ha, pos, Equiv.apply_symm_apply]
      rw [hpb, hpa] at hstep_lt
      exact lt_asymm hab hstep_lt
    by_cases hbc : S.pos u.castSucc b = c
    · have hac1 : S.pos u.castSucc a ≠ c1 := fun h => hne_swap ⟨hbc, h⟩
      have hac : S.pos u.castSucc a ≠ c := fun h => by rw [h, hbc] at hprev; exact lt_irrefl _ hprev
      rw [hbc, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac hac1]
      have : c.val < (S.pos u.castSucc a).val := hbc ▸ hprev
      have : (S.pos u.castSucc a).val ≠ c.val + 1 := fun hv => hac1 (Fin.ext hv)
      change c1.val < (S.pos u.castSucc a).val
      simp only [c, c1] at *; omega
    · by_cases hbc1 : S.pos u.castSucc b = c1
      · have hac : S.pos u.castSucc a ≠ c := fun h => by
          rw [h, hbc1] at hprev; change c1.val < c.val at hprev; simp only [c, c1] at hprev; omega
        have hac1 : S.pos u.castSucc a ≠ c1 := fun h => by
          rw [h, hbc1] at hprev; exact lt_irrefl _ hprev
        rw [hbc1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac hac1]
        have : c1.val < (S.pos u.castSucc a).val := hbc1 ▸ hprev
        change c.val < (S.pos u.castSucc a).val
        simp only [c, c1] at *; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hbc hbc1]
        by_cases hac : S.pos u.castSucc a = c
        · rw [hac, Equiv.swap_apply_left]
          have : (S.pos u.castSucc b).val < c.val := hac ▸ hprev
          change (S.pos u.castSucc b).val < c1.val
          simp only [c, c1] at *; omega
        · by_cases hac1 : S.pos u.castSucc a = c1
          · rw [hac1, Equiv.swap_apply_right]
            have : (S.pos u.castSucc b).val < c1.val := hac1 ▸ hprev
            have : (S.pos u.castSucc b).val ≠ c.val := fun hv => hbc (Fin.ext hv)
            change (S.pos u.castSucc b).val < c.val
            simp only [c, c1] at *; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hac hac1]
            exact hprev

/-- Number of steps in any `HalfPeriod n` is always `n.choose 2` (every pair swaps once). -/
public theorem N_eq_choose {n : ℕ} (S : HalfPeriod n) : S.N = n.choose 2 := by
  classical
  let invCount : Fin (S.N + 1) → ℕ := fun t =>
    (univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ S.pos t e.2 < S.pos t e.1)).card
  have h0 : invCount ⟨0, by omega⟩ = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [mem_filter, mem_univ, true_and, S.pos_start] at he
    exact lt_asymm he.1 he.2
  have hN : invCount ⟨S.N, by omega⟩ = n.choose 2 := by
    have hfilt : univ.filter (fun e : Fin n × Fin n =>
        e.1 < e.2 ∧ S.pos ⟨S.N, by omega⟩ e.2 < S.pos ⟨S.N, by omega⟩ e.1) =
        univ.filter (fun e : Fin n × Fin n => e.1 < e.2) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, S.pos_end, Fin.rev_lt_rev, and_self]
    change (univ.filter _).card = _
    rw [hfilt]
    have hpc : ((univ : Finset (Fin n)).powersetCard 2).card = n.choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hpc]
    refine Finset.card_bij (fun e _ => ({e.1, e.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he
      exact mem_powersetCard.mpr ⟨subset_univ _, Finset.card_pair (ne_of_lt he)⟩
    · intro e1 he1 e2 he2 heq
      simp only [mem_filter, mem_univ, true_and] at he1 he2
      have h1 : e1.1 ∈ ({e2.1, e2.2} : Finset (Fin n)) := by rw [← heq]; simp
      have h2 : e1.2 ∈ ({e2.1, e2.2} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (ne_of_lt he1 (h1.trans h2.symm)).elim
      · exact Prod.ext h1 h2
      · rw [h1, h2] at he1; exact (lt_asymm he1 he2).elim
      · exact (ne_of_lt he1 (h1.trans h2.symm)).elim
    · intro s hs
      rw [mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  have hstep : ∀ t : Fin S.N, invCount t.succ = invCount t.castSucc + 1 := by
    intro t
    let c : Fin n := ⟨S.col t, by have := S.hcol t; omega⟩
    let c1 : Fin n := ⟨S.col t + 1, S.hcol t⟩
    let a := S.perm t.castSucc c
    let b := S.perm t.castSucc c1
    have hab : a < b := (S.hstep t).1
    have hpa : S.pos t.castSucc a = c := by unfold pos; exact Equiv.symm_apply_apply _ _
    have hpb : S.pos t.castSucc b = c1 := by unfold pos; exact Equiv.symm_apply_apply _ _
    have hpa' : S.pos t.succ a = c1 := by rw [S.pos_step t, hpa, Equiv.swap_apply_left]
    have hpb' : S.pos t.succ b = c := by rw [S.pos_step t, hpb, Equiv.swap_apply_right]
    have hins : univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ S.pos t.succ e.2 < S.pos t.succ e.1) =
        insert (a, b) (univ.filter (fun e : Fin n × Fin n =>
          e.1 < e.2 ∧ S.pos t.castSucc e.2 < S.pos t.castSucc e.1)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq]
      by_cases hxy : x = a ∧ y = b
      · rcases hxy with ⟨rfl, rfl⟩
        rw [hpa', hpb', hpa, hpb]
        have hlt_c : c < c1 := by change S.col t < S.col t + 1; omega
        exact iff_of_true ⟨hab, hlt_c⟩ (Or.inl ⟨rfl, rfl⟩)
      · have hne_ab : ¬ (x = a ∧ y = b) := hxy
        simp only [hne_ab, false_or]
        constructor
        · intro ⟨hlt, hpos'⟩
          refine ⟨hlt, ?_⟩
          by_contra hle
          push Not at hle
          have hlt_pre : S.pos t.castSucc x < S.pos t.castSucc y :=
            lt_of_le_of_ne hle (fun heq => ne_of_lt hlt ((S.perm t.castSucc).symm.injective heq))
          rw [S.pos_step t, S.pos_step t] at hpos'
          by_cases hxc : S.pos t.castSucc x = c
          · have hxa : x = a := by rw [← hpa] at hxc; exact (S.perm t.castSucc).symm.injective hxc
            have hyb : y ≠ b := fun hy => hne_ab ⟨hxa, hy⟩
            have hyc1 : S.pos t.castSucc y ≠ c1 := fun hy => hyb ((S.perm t.castSucc).symm.injective (hy.trans hpb.symm))
            have hyc : S.pos t.castSucc y ≠ c := fun hy => by rw [hy, hxc] at hlt_pre; exact lt_irrefl _ hlt_pre
            rw [hxc, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyc hyc1] at hpos'
            have : c.val < (S.pos t.castSucc y).val := hxc ▸ hlt_pre
            have : (S.pos t.castSucc y).val ≠ c.val + 1 := fun hv => hyc1 (Fin.ext hv)
            change (S.pos t.castSucc y).val < c1.val at hpos'
            simp only [c, c1] at *; omega
          · by_cases hxc1 : S.pos t.castSucc x = c1
            · have hyc : S.pos t.castSucc y ≠ c := fun hy => by
                rw [hy, hxc1] at hlt_pre; change c1.val < c.val at hlt_pre; simp only [c, c1] at hlt_pre; omega
              have hyc1 : S.pos t.castSucc y ≠ c1 := fun hy => by rw [hy, hxc1] at hlt_pre; exact lt_irrefl _ hlt_pre
              rw [hxc1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyc hyc1] at hpos'
              have : c1.val < (S.pos t.castSucc y).val := hxc1 ▸ hlt_pre
              change (S.pos t.castSucc y).val < c.val at hpos'
              simp only [c, c1] at *; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hxc hxc1] at hpos'
              by_cases hyc : S.pos t.castSucc y = c
              · rw [hyc, Equiv.swap_apply_left] at hpos'
                have : (S.pos t.castSucc x).val < c.val := hyc ▸ hlt_pre
                change c1.val < (S.pos t.castSucc x).val at hpos'
                simp only [c, c1] at *; omega
              · by_cases hyc1 : S.pos t.castSucc y = c1
                · rw [hyc1, Equiv.swap_apply_right] at hpos'
                  have : (S.pos t.castSucc x).val < c1.val := hyc1 ▸ hlt_pre
                  have : (S.pos t.castSucc x).val ≠ c.val := fun hv => hxc (Fin.ext hv)
                  change c.val < (S.pos t.castSucc x).val at hpos'
                  simp only [c, c1] at *; omega
                · rw [Equiv.swap_apply_of_ne_of_ne hyc hyc1] at hpos'
                  exact lt_asymm hlt_pre hpos'
        · intro ⟨hlt, hpos⟩
          exact ⟨hlt, S.inv_preserved hlt (Nat.le_succ _) hpos⟩
    have hnot : (a, b) ∉ univ.filter (fun e : Fin n × Fin n =>
        e.1 < e.2 ∧ S.pos t.castSucc e.2 < S.pos t.castSucc e.1) := by
      simp only [mem_filter, mem_univ, true_and, hpa, hpb, not_and, not_lt]
      intro _; change S.col t ≤ S.col t + 1; omega
    change (univ.filter _).card = _
    rw [hins, card_insert_of_notMem hnot]
  have hind : ∀ k : ℕ, (hk : k ≤ S.N) → invCount ⟨k, by omega⟩ = k := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep ⟨k, by omega⟩
      have hcast : (⟨k, by omega⟩ : Fin S.N).castSucc = ⟨k, by omega⟩ := rfl
      have hsucc : (⟨k, by omega⟩ : Fin S.N).succ = ⟨k + 1, by omega⟩ := rfl
      rw [hcast, hsucc] at h2
      omega
  have := hind S.N le_rfl
  omega

/-- Reversing positions and labels of a `HalfPeriod n`. -/
@[expose] public def rev {n : ℕ} (S : HalfPeriod n) : HalfPeriod n where
  N := S.N
  perm := fun t => Fin.revPerm.trans ((S.perm t).trans Fin.revPerm)
  col := fun t => n - 2 - S.col t
  hcol := fun t => by have := S.hcol t; omega
  hstart := by
    apply Equiv.ext; intro i
    change Fin.rev (S.perm ⟨0, by omega⟩ (Fin.rev i)) = i
    rw [S.hstart]
    simp
  hend := fun i => by
    simp [S.hend]
  hstep := fun t => by
    dsimp only
    let c : Fin n := ⟨S.col t, by have := S.hcol t; omega⟩
    let c1 : Fin n := ⟨S.col t + 1, S.hcol t⟩
    let cr : Fin n := ⟨n - 2 - S.col t, by have := S.hcol t; omega⟩
    let cr1 : Fin n := ⟨n - 2 - S.col t + 1, by have := S.hcol t; omega⟩
    have hcr : Fin.rev cr = c1 := by ext; simp [Fin.rev, cr, c1]; have := S.hcol t; omega
    have hcr1 : Fin.rev cr1 = c := by ext; simp [Fin.rev, cr1, c]; have := S.hcol t; omega
    constructor
    · simp only [Equiv.trans_apply, Fin.revPerm_apply]
      rw [hcr, hcr1, Fin.rev_lt_rev]
      exact (S.hstep t).1
    · ext i
      simp only [Equiv.trans_apply, Fin.revPerm_apply, (S.hstep t).2]
      congr 1
      by_cases hi : i = cr
      · subst hi; rw [Equiv.swap_apply_left, hcr, hcr1, Equiv.swap_apply_right]
      · by_cases hi1 : i = cr1
        · subst hi1; rw [Equiv.swap_apply_right, hcr, hcr1, Equiv.swap_apply_left]
        · have hne1 : Fin.rev i ≠ c := fun h => hi1 (Fin.rev_injective (h.trans hcr1.symm))
          have hne2 : Fin.rev i ≠ c1 := fun h => hi (Fin.rev_injective (h.trans hcr.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hi hi1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

public theorem pos_rev {n : ℕ} (S : HalfPeriod n) (t : Fin (S.N + 1)) (x : Fin n) :
    S.rev.pos t x = Fin.rev (S.pos t (Fin.rev x)) := by
  unfold pos rev
  simp [Fin.revPerm]

public theorem ch_rev {n : ℕ} (S : HalfPeriod n) {c : ℕ} (hc : c + 1 < n) :
    S.rev.ch c = S.ch (n - 2 - c) := by
  unfold ch rev
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and]
  have := S.hcol t
  omega

public theorem Nle_rev {n : ℕ} (S : HalfPeriod n) {k : ℕ} (hk : 2 * k + 2 < n) :
    S.rev.Nle k = S.Nle k := by
  unfold Nle
  refine Finset.sum_congr rfl fun c hc => ?_
  have hck : c ≤ k := by simp [mem_range] at hc; omega
  rw [S.ch_rev (by omega), S.ch_rev (by omega)]
  have : n - 2 - (n - 2 - c) = c := by omega
  rw [this, add_comm]

/-- One-step cyclic shift of a `HalfPeriod n` (for `0 < S.N`). -/
@[expose] public def shift {n : ℕ} (S : HalfPeriod n) (hN : 0 < S.N) : HalfPeriod n :=
  let c0 : Fin n := ⟨S.col ⟨0, hN⟩, by have := S.hcol ⟨0, hN⟩; omega⟩
  let c01 : Fin n := ⟨S.col ⟨0, hN⟩ + 1, S.hcol ⟨0, hN⟩⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap c0 c01
  have hperm1 : S.perm ⟨1, by omega⟩ = τ := by
    have h := (S.hstep ⟨0, hN⟩).2
    have hcast : (⟨0, hN⟩ : Fin S.N).castSucc = ⟨0, by omega⟩ := rfl
    have hsucc : (⟨0, hN⟩ : Fin S.N).succ = ⟨1, by omega⟩ := rfl
    rw [hcast, hsucc, S.hstart, Equiv.trans_refl] at h
    exact h
  have hpos1_c0 : S.pos ⟨1, by omega⟩ c0 = c01 := by
    unfold pos; rw [hperm1, Equiv.symm_swap, Equiv.swap_apply_left]
  have hpos1_c01 : S.pos ⟨1, by omega⟩ c01 = c0 := by
    unfold pos; rw [hperm1, Equiv.symm_swap, Equiv.swap_apply_right]
  have hinv_c0 : ∀ t : Fin (S.N + 1), 1 ≤ t.val → S.pos t c01 < S.pos t c0 := by
    intro t ht
    have hlt0 : c0 < c01 := by change S.col ⟨0, hN⟩ < S.col ⟨0, hN⟩ + 1; omega
    have hlt1 : S.pos ⟨1, by omega⟩ c01 < S.pos ⟨1, by omega⟩ c0 := by
      rw [hpos1_c0, hpos1_c01]; exact hlt0
    exact S.inv_preserved hlt0 ht hlt1
  { N := S.N
    perm := fun t =>
      if ht : t.val < S.N then (S.perm ⟨t.val + 1, by omega⟩).trans τ else Fin.revPerm
    col := fun t =>
      if ht : t.val + 1 < S.N then S.col ⟨t.val + 1, ht⟩ else n - 2 - S.col ⟨0, hN⟩
    hcol := fun t => by
      split_ifs with ht
      · exact S.hcol ⟨t.val + 1, ht⟩
      · have := S.hcol ⟨0, hN⟩; omega
    hstart := by
      simp only [hN, ↓reduceDIte, zero_add, hperm1]
      ext i; simp [τ]
    hend := fun i => by
      simp only [lt_irrefl, ↓reduceDIte, Fin.revPerm_apply]
    hstep := fun t => by
      dsimp only
      by_cases ht : t.val + 1 < S.N
      · simp only [ht, ↓reduceDIte, Fin.val_castSucc, t.isLt, Fin.val_succ]
        have hst := S.hstep ⟨t.val + 1, ht⟩
        let c : Fin n := ⟨S.col ⟨t.val + 1, ht⟩, by have := S.hcol ⟨t.val + 1, ht⟩; omega⟩
        let c1 : Fin n := ⟨S.col ⟨t.val + 1, ht⟩ + 1, S.hcol ⟨t.val + 1, ht⟩⟩
        have hlt_orig : S.perm ⟨t.val + 1, by omega⟩ c < S.perm ⟨t.val + 1, by omega⟩ c1 := hst.1
        constructor
        · simp only [Equiv.trans_apply]
          have hne_pair : ¬ (S.perm ⟨t.val + 1, by omega⟩ c = c0 ∧ S.perm ⟨t.val + 1, by omega⟩ c1 = c01) := by
            rintro ⟨h1, h2⟩
            have hinv := hinv_c0 ⟨t.val + 1, by omega⟩ (by simp)
            have hp0 : S.pos ⟨t.val + 1, by omega⟩ c0 = c := by
              unfold pos; rw [Equiv.symm_apply_eq]; exact h1.symm
            have hp01 : S.pos ⟨t.val + 1, by omega⟩ c01 = c1 := by
              unfold pos; rw [Equiv.symm_apply_eq]; exact h2.symm
            rw [hp0, hp01] at hinv
            change S.col ⟨t.val + 1, ht⟩ + 1 < S.col ⟨t.val + 1, ht⟩ at hinv
            omega
          let a := S.perm ⟨t.val + 1, by omega⟩ c
          let b := S.perm ⟨t.val + 1, by omega⟩ c1
          change a < b at hlt_orig
          change τ a < τ b
          by_cases ha0 : a = c0
          · have hb1 : b ≠ c01 := fun hb => hne_pair ⟨ha0, hb⟩
            have hb0 : b ≠ c0 := fun hb => by rw [hb, ha0] at hlt_orig; exact lt_irrefl _ hlt_orig
            rw [ha0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
            have : c0.val < b.val := ha0 ▸ hlt_orig
            have : b.val ≠ c0.val + 1 := fun hv => hb1 (Fin.ext hv)
            change c01.val < b.val; simp only [c0, c01] at *; omega
          · by_cases ha1 : a = c01
            · have hb0 : b ≠ c0 := fun hb => by
                rw [hb, ha1] at hlt_orig; change c01.val < c0.val at hlt_orig; simp only [c0, c01] at hlt_orig; omega
              have hb1 : b ≠ c01 := fun hb => by rw [hb, ha1] at hlt_orig; exact lt_irrefl _ hlt_orig
              rw [ha1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
              have : c01.val < b.val := ha1 ▸ hlt_orig
              change c0.val < b.val; simp only [c0, c01] at *; omega
            · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
              by_cases hb0 : b = c0
              · rw [hb0, Equiv.swap_apply_left]
                have : a.val < c0.val := hb0 ▸ hlt_orig
                change a.val < c01.val; simp only [c0, c01] at *; omega
              · by_cases hb1 : b = c01
                · rw [hb1, Equiv.swap_apply_right]
                  have : a.val < c01.val := hb1 ▸ hlt_orig
                  have : a.val ≠ c0.val := fun hv => ha0 (Fin.ext hv)
                  change a.val < c0.val; simp only [c0, c01] at *; omega
                · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]
                  exact hlt_orig
        · have hsucc_eq : (⟨t.val + 1, ht⟩ : Fin S.N).succ = ⟨t.val + 1 + 1, by omega⟩ := rfl
          have hcast_eq : (⟨t.val + 1, ht⟩ : Fin S.N).castSucc = ⟨t.val + 1, by omega⟩ := rfl
          have hst2 := hst.2
          rw [hsucc_eq, hcast_eq] at hst2
          rw [hst2, Equiv.trans_assoc]
      · have ht_eq : t.val + 1 = S.N := by have := t.isLt; omega
        simp only [↓reduceDIte, Fin.val_castSucc, t.isLt, Fin.val_succ, ht_eq, lt_irrefl]
        let cr : Fin n := ⟨n - 2 - S.col ⟨0, hN⟩, by have := S.hcol ⟨0, hN⟩; omega⟩
        let cr1 : Fin n := ⟨n - 2 - S.col ⟨0, hN⟩ + 1, by have := S.hcol ⟨0, hN⟩; omega⟩
        have hcr : Fin.rev cr = c01 := by ext; simp [Fin.rev, cr, c01]; have := S.hcol ⟨0, hN⟩; omega
        have hcr1 : Fin.rev cr1 = c0 := by ext; simp [Fin.rev, cr1, c0]; have := S.hcol ⟨0, hN⟩; omega
        have hpermN : S.perm ⟨S.N, by omega⟩ = Fin.revPerm := by
          apply Equiv.ext; intro i
          exact S.hend i
        rw [hpermN]
        constructor
        · change τ (Fin.rev cr) < τ (Fin.rev cr1)
          rw [hcr, hcr1]
          simp only [τ, Equiv.swap_apply_right, Equiv.swap_apply_left]
          change S.col ⟨0, hN⟩ < S.col ⟨0, hN⟩ + 1; omega
        · ext i
          simp only [Equiv.trans_apply, Fin.revPerm_apply, τ]
          by_cases hi : i = cr
          · subst hi; rw [Equiv.swap_apply_left, hcr, hcr1, Equiv.swap_apply_left]
          · by_cases hi1 : i = cr1
            · subst hi1; rw [Equiv.swap_apply_right, hcr, hcr1, Equiv.swap_apply_right]
            · have hne1 : Fin.rev i ≠ c0 := fun h => hi1 (Fin.rev_injective (h.trans hcr1.symm))
              have hne2 : Fin.rev i ≠ c01 := fun h => hi (Fin.rev_injective (h.trans hcr.symm))
              rw [Equiv.swap_apply_of_ne_of_ne hi hi1, Equiv.swap_apply_of_ne_of_ne hne1 hne2] }

public theorem Nle_shift {n : ℕ} (S : HalfPeriod n) (hN : 0 < S.N) {k : ℕ} (hk : 2 * k + 2 < n) :
    (S.shift hN).Nle k = S.Nle k := by
  have hpair : ∀ c : ℕ, c + 1 < n → c < n - 2 - c →
      (S.shift hN).ch c + (S.shift hN).ch (n - 2 - c) = S.ch c + S.ch (n - 2 - c) := by
    intro c hc hlt
    have hshiftN : (S.shift hN).N = S.N := rfl
    have hdisj : Disjoint (univ.filter (fun t : Fin S.N => S.col t = c))
        (univ.filter (fun t : Fin S.N => S.col t = n - 2 - c)) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [mem_filter] at h1 h2; omega
    have hdisj' : Disjoint (univ.filter (fun t : Fin (S.shift hN).N => (S.shift hN).col t = c))
        (univ.filter (fun t : Fin (S.shift hN).N => (S.shift hN).col t = n - 2 - c)) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [mem_filter] at h1 h2; omega
    unfold ch
    rw [← card_union_of_disjoint hdisj, ← card_union_of_disjoint hdisj']
    let rot : Fin S.N → Fin S.N := fun t =>
      if ht : t.val + 1 < S.N then ⟨t.val + 1, ht⟩ else ⟨0, hN⟩
    refine Finset.card_bij (fun t _ => rot t) ?_ ?_ ?_
    · intro t ht
      simp only [mem_union, mem_filter, mem_univ, true_and] at ht ⊢
      dsimp only [rot, shift] at ht ⊢
      split_ifs at ht ⊢ with h1
      · exact ht
      · have h0lt := S.hcol ⟨0, hN⟩
        rcases ht with h | h <;> [right; left] <;> omega
    · intro t1 _ t2 _ heq
      dsimp only [rot] at heq
      split_ifs at heq with h1 h2
      · ext; have := congrArg Fin.val heq; simp at this; omega
      · have := congrArg Fin.val heq; simp at this
      · have := congrArg Fin.val heq; simp at this
      · ext; have := t1.isLt; have := t2.isLt; omega
    · intro u hu
      simp only [mem_union, mem_filter, mem_univ, true_and] at hu
      by_cases hu0 : u.val = 0
      · refine ⟨⟨S.N - 1, by rw [hshiftN]; omega⟩, ?_, ?_⟩
        · simp only [mem_union, mem_filter, mem_univ, true_and]; dsimp only [shift]
          have hnot : ¬ (S.N - 1 + 1 < S.N) := by omega
          simp only [hnot, ↓reduceDIte]
          have hu_eq : u = ⟨0, hN⟩ := by ext; exact hu0
          rw [hu_eq] at hu
          have h0lt := S.hcol ⟨0, hN⟩
          rcases hu with h | h <;> [right; left] <;> omega
        · dsimp only [rot]
          have hnot : ¬ (S.N - 1 + 1 < S.N) := by omega
          simp only [hnot, ↓reduceDIte]
          ext; exact hu0.symm
      · refine ⟨⟨u.val - 1, by rw [hshiftN]; omega⟩, ?_, ?_⟩
        · simp only [mem_union, mem_filter, mem_univ, true_and]; dsimp only [shift]
          have hlt' : u.val - 1 + 1 < S.N := by have := u.isLt; omega
          simp only [hlt', ↓reduceDIte]
          have hu_eq : (⟨u.val - 1 + 1, hlt'⟩ : Fin S.N) = u := by ext; simp; omega
          rwa [hu_eq]
        · dsimp only [rot]
          have hlt' : u.val - 1 + 1 < S.N := by have := u.isLt; omega
          simp only [hlt', ↓reduceDIte]
          ext; simp; omega
  unfold Nle
  refine Finset.sum_congr rfl fun c hc => ?_
  have hck : c ≤ k := by simp [mem_range] at hc; omega
  exact hpair c (by omega) (by omega)

/-- Inverse of `Fin.succAbove q` on elements `x ≠ q`. -/
private def predSkip {n : ℕ} (q x : Fin (n + 1)) (hx : x ≠ q) : Fin n :=
  if h : x.val < q.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ q.val := fun hv => hx (Fin.ext hv)
    omega⟩

private theorem predSkip_congr {n : ℕ} {q x y : Fin (n + 1)} {hx : x ≠ q} {hy : y ≠ q} (h : x = y) :
    predSkip q x hx = predSkip q y hy := by
  subst h; rfl

private theorem succAbove_predSkip {n : ℕ} {q x : Fin (n + 1)} (hx : x ≠ q) :
    q.succAbove (predSkip q x hx) = x := by
  unfold predSkip
  have hne : x.val ≠ q.val := fun hv => hx (Fin.ext hv)
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt]
    · ext; simp
    · change x.val < q.val; exact h
  · rw [Fin.succAbove_of_le_castSucc]
    · ext; simp; omega
    · change q.val ≤ x.val - 1; omega

private theorem predSkip_succAbove {n : ℕ} (q : Fin (n + 1)) (i : Fin n) :
    predSkip q (q.succAbove i) (Fin.succAbove_ne q i) = i := by
  apply Fin.succAbove_right_injective (p := q)
  exact succAbove_predSkip (Fin.succAbove_ne q i)

private theorem predSkip_lt {n : ℕ} {q a b : Fin (n + 1)} (ha : a ≠ q) (hb : b ≠ q) (hab : a < b) :
    predSkip q a ha < predSkip q b hb := by
  have hna : a.val ≠ q.val := fun h => ha (Fin.ext h)
  have hnb : b.val ≠ q.val := fun h => hb (Fin.ext h)
  have hlt : a.val < b.val := hab
  change (predSkip q a ha).val < (predSkip q b hb).val
  unfold predSkip
  split_ifs <;> simp <;> omega

private theorem perm_succAbove_ne {n : ℕ} (q : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    π ((π.symm q).succAbove i) ≠ q := by
  intro heq
  exact Fin.succAbove_ne (π.symm q) i (π.injective (heq.trans (Equiv.apply_symm_apply π q).symm))

/-- Delete an arbitrary element `q : Fin (n + 1)` from a permutation `π : Equiv.Perm (Fin (n + 1))`. -/
private noncomputable def delElemPerm {n : ℕ} (q : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i => predSkip q (π ((π.symm q).succAbove i)) (perm_succAbove_ne q π i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : π ((π.symm q).succAbove i) = π ((π.symm q).succAbove j) := by
      have hi := succAbove_predSkip (perm_succAbove_ne q π i)
      have hj := succAbove_predSkip (perm_succAbove_ne q π j)
      rw [← hi, ← hj]
      exact congrArg q.succAbove hij
    exact Fin.succAbove_right_injective (π.injective h1)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private theorem delElemPerm_apply {n : ℕ} (q : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    delElemPerm q π i = predSkip q (π ((π.symm q).succAbove i)) (perm_succAbove_ne q π i) := rfl

private theorem delElemPerm_refl {n : ℕ} (q : Fin (n + 1)) :
    delElemPerm q (Equiv.refl (Fin (n + 1))) = Equiv.refl (Fin n) := by
  apply Equiv.ext; intro i
  rw [delElemPerm_apply]
  exact predSkip_succAbove q i

private theorem delElemPerm_rev {n : ℕ} (q : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i : Fin (n + 1), π i = Fin.rev i) (i : Fin n) :
    delElemPerm q π i = Fin.rev i := by
  rw [delElemPerm_apply]
  have hsymm : π.symm q = Fin.rev q := by
    rw [Equiv.symm_apply_eq, h, Fin.rev_rev]
  apply Fin.succAbove_right_injective (p := q)
  rw [succAbove_predSkip, hsymm, h, Fin.rev_succAbove]
  simp

private theorem delElemPerm_swap_involving {n : ℕ} (q : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    {c : ℕ} (hc : c + 1 < n + 1)
    (hq : π ⟨c, by omega⟩ = q ∨ π ⟨c + 1, hc⟩ = q) :
    delElemPerm q ((Equiv.swap ⟨c, by omega⟩ ⟨c + 1, hc⟩).trans π) = delElemPerm q π := by
  let c0 : Fin (n + 1) := ⟨c, by omega⟩
  let c1 : Fin (n + 1) := ⟨c + 1, hc⟩
  apply Equiv.ext; intro i
  rw [delElemPerm_apply, delElemPerm_apply]
  apply predSkip_congr
  rcases hq with hq0 | hq1
  · have hp1 : π.symm q = c0 := by rw [Equiv.symm_apply_eq]; exact hq0.symm
    have hp2 : ((Equiv.swap c0 c1).trans π).symm q = c1 := by
      rw [Equiv.symm_trans_apply, hp1, Equiv.symm_swap, Equiv.swap_apply_left]
    rw [hp1, hp2]; simp only [Equiv.trans_apply]; congr 1
    by_cases hi : i.val < c
    · have h1 : c1.succAbove i = ⟨i.val, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]; rfl; change i.val < c + 1; omega
      have h2 : c0.succAbove i = ⟨i.val, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]; rfl; change i.val < c; omega
      rw [h1, h2, Equiv.swap_apply_of_ne_of_ne] <;>
        (intro heq; have := congrArg Fin.val heq; simp at this; omega)
    · by_cases hi2 : i.val = c
      · have h1 : c1.succAbove i = c0 := by
          rw [Fin.succAbove_of_castSucc_lt]; ext; simp [c0, hi2]; change i.val < c + 1; omega
        have h2 : c0.succAbove i = c1 := by
          rw [Fin.succAbove_of_le_castSucc]; ext; simp [c1, hi2]; change c ≤ i.val; omega
        rw [h1, h2, Equiv.swap_apply_left]
      · have h1 : c1.succAbove i = ⟨i.val + 1, by omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc]; rfl; change c + 1 ≤ i.val; omega
        have h2 : c0.succAbove i = ⟨i.val + 1, by omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc]; rfl; change c ≤ i.val; omega
        rw [h1, h2, Equiv.swap_apply_of_ne_of_ne] <;>
          (intro heq; have := congrArg Fin.val heq; simp at this; omega)
  · have hp1 : π.symm q = c1 := by rw [Equiv.symm_apply_eq]; exact hq1.symm
    have hp2 : ((Equiv.swap c0 c1).trans π).symm q = c0 := by
      rw [Equiv.symm_trans_apply, hp1, Equiv.symm_swap, Equiv.swap_apply_right]
    rw [hp1, hp2]; simp only [Equiv.trans_apply]; congr 1
    by_cases hi : i.val < c
    · have h1 : c0.succAbove i = ⟨i.val, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]; rfl; change i.val < c; omega
      have h2 : c1.succAbove i = ⟨i.val, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]; rfl; change i.val < c + 1; omega
      rw [h1, h2, Equiv.swap_apply_of_ne_of_ne] <;>
        (intro heq; have := congrArg Fin.val heq; simp at this; omega)
    · by_cases hi2 : i.val = c
      · have h1 : c0.succAbove i = c1 := by
          rw [Fin.succAbove_of_le_castSucc]; ext; simp [c1, hi2]; change c ≤ i.val; omega
        have h2 : c1.succAbove i = c0 := by
          rw [Fin.succAbove_of_castSucc_lt]; ext; simp [c0, hi2]; change i.val < c + 1; omega
        rw [h1, h2, Equiv.swap_apply_right]
      · have h1 : c0.succAbove i = ⟨i.val + 1, by omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc]; rfl; change c ≤ i.val; omega
        have h2 : c1.succAbove i = ⟨i.val + 1, by omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc]; rfl; change c + 1 ≤ i.val; omega
        rw [h1, h2, Equiv.swap_apply_of_ne_of_ne] <;>
          (intro heq; have := congrArg Fin.val heq; simp at this; omega)

private theorem delElemPerm_swap_before {n : ℕ} (q : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    {c : ℕ} (hc : c + 1 < n) (hgt : c + 1 < (π.symm q).val) :
    delElemPerm q ((Equiv.swap ⟨c, by omega⟩ ⟨c + 1, by omega⟩).trans π) =
      (Equiv.swap ⟨c, by omega⟩ ⟨c + 1, hc⟩).trans (delElemPerm q π) := by
  let p := π.symm q
  let c0 : Fin (n + 1) := ⟨c, by omega⟩
  let c1 : Fin (n + 1) := ⟨c + 1, by omega⟩
  have hp_ne0 : p ≠ c0 := fun h => by have := congrArg Fin.val h; simp [c0] at this; omega
  have hp_ne1 : p ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c1] at this; omega
  have hp2 : ((Equiv.swap c0 c1).trans π).symm q = p := by
    rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hp_ne0 hp_ne1]
  apply Equiv.ext; intro i
  rw [Equiv.trans_apply, delElemPerm_apply, delElemPerm_apply]
  apply predSkip_congr
  rw [hp2]
  simp only [Equiv.trans_apply]
  congr 1
  have ha : p.succAbove ⟨c, by omega⟩ = c0 := by
    rw [Fin.succAbove_of_castSucc_lt]; rfl; change c < p.val; omega
  have hb : p.succAbove ⟨c + 1, hc⟩ = c1 := by
    rw [Fin.succAbove_of_castSucc_lt]; rfl; change c + 1 < p.val; omega
  by_cases hi0 : i = ⟨c, by omega⟩
  · subst hi0; rw [Equiv.swap_apply_left, ha, hb, Equiv.swap_apply_left]
  · by_cases hi1 : i = ⟨c + 1, hc⟩
    · subst hi1; rw [Equiv.swap_apply_right, ha, hb, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
      have hne0 : p.succAbove i ≠ c0 := fun h => hi0 (Fin.succAbove_right_injective (h.trans ha.symm))
      have hne1 : p.succAbove i ≠ c1 := fun h => hi1 (Fin.succAbove_right_injective (h.trans hb.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]

private theorem delElemPerm_swap_after {n : ℕ} (q : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    {c : ℕ} (hc : c + 1 < n) (hlt : (π.symm q).val < c + 1) :
    delElemPerm q ((Equiv.swap ⟨c + 1, by omega⟩ ⟨c + 2, by omega⟩).trans π) =
      (Equiv.swap ⟨c, by omega⟩ ⟨c + 1, hc⟩).trans (delElemPerm q π) := by
  let p := π.symm q
  let c1 : Fin (n + 1) := ⟨c + 1, by omega⟩
  let c2 : Fin (n + 1) := ⟨c + 2, by omega⟩
  have hp_ne1 : p ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c1] at this; omega
  have hp_ne2 : p ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c2] at this; omega
  have hp2 : ((Equiv.swap c1 c2).trans π).symm q = p := by
    rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hp_ne1 hp_ne2]
  apply Equiv.ext; intro i
  rw [Equiv.trans_apply, delElemPerm_apply, delElemPerm_apply]
  apply predSkip_congr
  rw [hp2]
  simp only [Equiv.trans_apply]
  congr 1
  have ha : p.succAbove ⟨c, by omega⟩ = c1 := by
    rw [Fin.succAbove_of_le_castSucc]; rfl; change p.val ≤ c; omega
  have hb : p.succAbove ⟨c + 1, hc⟩ = c2 := by
    rw [Fin.succAbove_of_le_castSucc]; rfl; change p.val ≤ c + 1; omega
  by_cases hi0 : i = ⟨c, by omega⟩
  · subst hi0; rw [Equiv.swap_apply_left, ha, hb, Equiv.swap_apply_left]
  · by_cases hi1 : i = ⟨c + 1, hc⟩
    · subst hi1; rw [Equiv.swap_apply_right, ha, hb, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
      have hne1 : p.succAbove i ≠ c1 := fun h => hi0 (Fin.succAbove_right_injective (h.trans ha.symm))
      have hne2 : p.succAbove i ≠ c2 := fun h => hi1 (Fin.succAbove_right_injective (h.trans hb.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Delete an arbitrary element `q : Fin (n + 1)` from `S : HalfPeriod (n + 1)`, returning
`S' : HalfPeriod n` together with the strict order embedding `emb : Fin S'.N ↪o Fin S.N`
of surviving swaps and their exact column relation. -/
private noncomputable def deleteElem {n : ℕ} (S : HalfPeriod (n + 1)) (q : Fin (n + 1)) :
    { S' : HalfPeriod n //
      ∃ emb : Fin S'.N ↪o Fin S.N,
        (∀ t : Fin S.N, t ∈ Set.range emb ↔
          S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ ≠ q ∧
          S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ ≠ q) ∧
        (∀ u : Fin S'.N,
          S'.col u = if S.col (emb u) + 1 < (S.pos (emb u).castSucc q).val
            then S.col (emb u) else S.col (emb u) - 1) ∧
        (∀ u : Fin S'.N,
          S.col (emb u) + 1 < (S.pos (emb u).castSucc q).val ∨
          (S.pos (emb u).castSucc q).val < S.col (emb u)) ∧
        (∀ (ℓ : Fin (S.N + 1)) (u0 : Fin (S'.N + 1)),
          (∀ u : Fin S'.N, u.val < u0.val ↔ (emb u).val < ℓ.val) →
          S'.perm u0 = delElemPerm q (S.perm ℓ)) } := by
  classical
  let keep : Finset (Fin S.N) :=
    univ.filter (fun t =>
      S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ ≠ q ∧
      S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ ≠ q)
  let N' := keep.card
  let emb : Fin N' ↪o Fin S.N := keep.orderEmbOfFin rfl
  let idx : Fin (N' + 1) → Fin (S.N + 1) := fun u =>
    if h : u.val < N' then (emb ⟨u.val, h⟩).castSucc else ⟨S.N, by omega⟩
  have hconst : ∀ s t : Fin (S.N + 1), s ≤ t →
      (∀ r : Fin S.N, s.val ≤ r.val → r.val < t.val → r ∉ keep) →
      delElemPerm q (S.perm t) = delElemPerm q (S.perm s) := by
    intro s t hst hno
    suffices ∀ d : ℕ, ∀ s : Fin (S.N + 1), (hd : s.val + d ≤ S.N) →
        (∀ r : Fin S.N, s.val ≤ r.val → r.val < s.val + d → r ∉ keep) →
        delElemPerm q (S.perm ⟨s.val + d, by omega⟩) = delElemPerm q (S.perm s) by
      have := this (t.val - s.val) s (by omega) (fun r hr1 hr2 => hno r hr1 (by omega))
      have heq : (⟨s.val + (t.val - s.val), by omega⟩ : Fin (S.N + 1)) = t := by ext; simp; omega
      rwa [heq] at this
    intro d
    induction d with
    | zero => intro s _ _; simp
    | succ d ih =>
      intro s hd hno'
      have hprev := ih s (by omega) (fun r hr1 hr2 => hno' r hr1 (by omega))
      let r : Fin S.N := ⟨s.val + d, by omega⟩
      have hr_not : r ∉ keep := hno' r (by simp [r]) (by simp [r])
      simp only [keep, mem_filter, mem_univ, true_and, not_and_or, not_not] at hr_not
      have hcast : r.castSucc = ⟨s.val + d, by omega⟩ := rfl
      have hsucc : r.succ = ⟨s.val + (d + 1), by omega⟩ := by ext; simp [r]; omega
      rw [← hsucc, (S.hstep r).2, delElemPerm_swap_involving q _ (S.hcol r) hr_not, hcast, hprev]
  have hkeep_dichot : ∀ t ∈ keep,
      S.col t + 1 < (S.pos t.castSucc q).val ∨ (S.pos t.castSucc q).val < S.col t := by
    intro t ht
    simp only [keep, mem_filter, mem_univ, true_and] at ht
    have hne0 : (S.pos t.castSucc q).val ≠ S.col t := by
      intro hv
      apply ht.1
      have : (⟨S.col t, by have := S.hcol t; omega⟩ : Fin (n + 1)) = S.pos t.castSucc q := Fin.ext hv.symm
      rw [this, pos, Equiv.apply_symm_apply]
    have hne1 : (S.pos t.castSucc q).val ≠ S.col t + 1 := by
      intro hv
      apply ht.2
      have : (⟨S.col t + 1, S.hcol t⟩ : Fin (n + 1)) = S.pos t.castSucc q := Fin.ext hv.symm
      rw [this, pos, Equiv.apply_symm_apply]
    omega
  let col' : Fin N' → ℕ := fun u =>
    let t := emb u
    if S.col t + 1 < (S.pos t.castSucc q).val then S.col t else S.col t - 1
  have hcol' : ∀ u : Fin N', col' u + 1 < n := by
    intro u
    have ht : emb u ∈ keep := orderEmbOfFin_mem keep rfl u
    dsimp only [col']
    split_ifs with h
    · have := (S.pos (emb u).castSucc q).isLt; omega
    · have hlt := S.hcol (emb u)
      rcases hkeep_dichot (emb u) ht with h1 | h2 <;> omega
  have hno_between : ∀ u : Fin N', ∀ r : Fin S.N,
      (emb u).succ.val ≤ r.val → r.val < (idx u.succ).val → r ∉ keep := by
    intro u r hr1 hr2 hrk
    obtain ⟨v, hv⟩ : ∃ v : Fin N', emb v = r := by
      have : r ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hrk
      exact this
    have huv : u < v := by
      by_contra hle; push Not at hle
      have := emb.monotone hle
      rw [hv] at this
      simp at hr1
      have : r.val ≤ (emb u).val := this
      omega
    dsimp only [idx] at hr2
    split_ifs at hr2 with hu1
    · have hvle : (⟨u.val + 1, hu1⟩ : Fin N') ≤ v := by change u.val + 1 ≤ v.val; exact huv
      have := emb.monotone hvle
      rw [hv] at this
      have : (emb ⟨u.val + 1, hu1⟩).val ≤ r.val := this
      simp at hr2; omega
    · have h1 : u.val + 1 ≤ v.val := huv
      have h2 : u.succ.val = u.val + 1 := Fin.val_succ u
      have h3 := v.isLt
      omega
  have hperm_start : delElemPerm q (S.perm (idx ⟨0, by omega⟩)) = Equiv.refl (Fin n) := by
    have h0 := hconst ⟨0, by omega⟩ (idx ⟨0, by omega⟩) (Nat.zero_le _) (by
      intro r _ hr2 hrk
      have : r ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hrk
      obtain ⟨v, hv⟩ := this
      dsimp only [idx] at hr2
      split_ifs at hr2 with hN'
      · have hle : (⟨0, hN'⟩ : Fin N') ≤ v := Nat.zero_le _
        have := emb.monotone hle
        rw [hv] at this
        have : (emb ⟨0, hN'⟩).val ≤ r.val := this
        simp at hr2; omega
      · have := v.isLt; omega)
    rw [h0, S.hstart, delElemPerm_refl]
  have hperm_end : ∀ i : Fin n, delElemPerm q (S.perm (idx ⟨N', by omega⟩)) i = Fin.rev i := by
    intro i
    have hidx : idx ⟨N', by omega⟩ = ⟨S.N, by omega⟩ := by simp [idx]
    rw [hidx]
    exact delElemPerm_rev q _ S.hend i
  -- predSkip_lt is already proved above
  have hperm_step : ∀ u : Fin N',
      let c : Fin n := ⟨col' u, by have := hcol' u; omega⟩
      let c1 : Fin n := ⟨col' u + 1, hcol' u⟩
      delElemPerm q (S.perm (idx u.castSucc)) c < delElemPerm q (S.perm (idx u.castSucc)) c1 ∧
      delElemPerm q (S.perm (idx u.succ)) =
        (Equiv.swap c c1).trans (delElemPerm q (S.perm (idx u.castSucc))) := by
    intro u c c1
    have ht : emb u ∈ keep := orderEmbOfFin_mem keep rfl u
    have ht' := (mem_filter.mp ht).2
    have hidx_u : idx u.castSucc = (emb u).castSucc := by simp [idx, u.isLt]
    have hle_succ : (emb u).succ ≤ idx u.succ := by
      dsimp only [idx]
      split_ifs with hu1
      · have hlt : emb u < emb ⟨u.val + 1, hu1⟩ := emb.strictMono (by change u.val < u.val + 1; omega)
        change (emb u).val + 1 ≤ (emb ⟨u.val + 1, hu1⟩).val
        exact hlt
      · change (emb u).val + 1 ≤ S.N; exact (emb u).isLt
    have hconst_u := hconst (emb u).succ (idx u.succ) hle_succ (hno_between u)
    rw [hidx_u, hconst_u, (S.hstep (emb u)).2]
    let t := emb u
    let p := (S.perm t.castSucc).symm q
    have hstep_lt := (S.hstep t).1
    rcases hkeep_dichot t ht with hgt | hlt
    · have hp_gt : S.col t + 1 < p.val := hgt
      have hcu : col' u = S.col t := by simp [col', t, hgt]
      have hca : p.succAbove c = ⟨S.col t, by have := S.hcol t; omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]; ext; simp [c, hcu]; change c.val < p.val; simp [c, hcu]; omega
      have hcb : p.succAbove c1 = ⟨S.col t + 1, S.hcol t⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]; ext; simp [c1, hcu]; change c1.val < p.val; simp [c1, hcu]; omega
      constructor
      · rw [delElemPerm_apply, delElemPerm_apply]
        have h1 : predSkip q (S.perm t.castSucc ((S.perm t.castSucc).symm q |>.succAbove c))
            (perm_succAbove_ne q (S.perm t.castSucc) c) =
            predSkip q (S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩) ht'.1 :=
          predSkip_congr (congrArg (S.perm t.castSucc) hca)
        have h2 : predSkip q (S.perm t.castSucc ((S.perm t.castSucc).symm q |>.succAbove c1))
            (perm_succAbove_ne q (S.perm t.castSucc) c1) =
            predSkip q (S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩) ht'.2 :=
          predSkip_congr (congrArg (S.perm t.castSucc) hcb)
        rw [h1, h2]
        exact predSkip_lt ht'.1 ht'.2 hstep_lt
      · have hsw := delElemPerm_swap_before q (S.perm t.castSucc) (by have := hcol' u; omega : S.col t + 1 < n) hp_gt
        have hc_eq : c = ⟨S.col t, by have := hcol' u; omega⟩ := by ext; simp [c, hcu]
        have hc1_eq : c1 = ⟨S.col t + 1, by have := hcol' u; omega⟩ := by ext; simp [c1, hcu]
        rw [hc_eq, hc1_eq]; exact hsw
    · have hp_lt : p.val < S.col t := hlt
      have hcu : col' u = S.col t - 1 := by
        have hnot : ¬ (S.col t + 1 < (S.pos t.castSucc q).val) := by omega
        simp [col', t, hnot]
      have hca : p.succAbove c = ⟨S.col t, by have := S.hcol t; omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc]; ext; simp [c, hcu]; omega; change p.val ≤ c.val; simp [c, hcu]; omega
      have hcb : p.succAbove c1 = ⟨S.col t + 1, S.hcol t⟩ := by
        rw [Fin.succAbove_of_le_castSucc]; ext; simp [c1, hcu]; omega; change p.val ≤ c1.val; simp [c1, hcu]; omega
      constructor
      · rw [delElemPerm_apply, delElemPerm_apply]
        have h1 : predSkip q (S.perm t.castSucc ((S.perm t.castSucc).symm q |>.succAbove c))
            (perm_succAbove_ne q (S.perm t.castSucc) c) =
            predSkip q (S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩) ht'.1 :=
          predSkip_congr (congrArg (S.perm t.castSucc) hca)
        have h2 : predSkip q (S.perm t.castSucc ((S.perm t.castSucc).symm q |>.succAbove c1))
            (perm_succAbove_ne q (S.perm t.castSucc) c1) =
            predSkip q (S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩) ht'.2 :=
          predSkip_congr (congrArg (S.perm t.castSucc) hcb)
        rw [h1, h2]
        exact predSkip_lt ht'.1 ht'.2 hstep_lt
      · have hsw := delElemPerm_swap_after q (S.perm t.castSucc) (c := S.col t - 1)
          (by have := hcol' u; omega) (by show p.val < S.col t - 1 + 1; omega)
        have heq1 : (⟨S.col t - 1 + 1, by have := S.hcol t; omega⟩ : Fin (n + 1)) =
            ⟨S.col t, by have := S.hcol t; omega⟩ := by ext; simp; omega
        have heq2 : (⟨S.col t - 1 + 2, by have := S.hcol t; omega⟩ : Fin (n + 1)) =
            ⟨S.col t + 1, S.hcol t⟩ := by ext; simp; omega
        rw [heq1, heq2] at hsw
        have hc_eq : c = ⟨S.col t - 1, by have := hcol' u; omega⟩ := by ext; simp [c, hcu]
        have hc1_eq : c1 = ⟨S.col t - 1 + 1, by have := hcol' u; omega⟩ := by ext; simp [c1, hcu]
        rw [hc_eq, hc1_eq]; exact hsw
  let S' : HalfPeriod n :=
    { N := N'
      perm := fun u => delElemPerm q (S.perm (idx u))
      col := col'
      hcol := hcol'
      hstart := hperm_start
      hend := hperm_end
      hstep := hperm_step }
  refine ⟨S', emb, ?_, fun _ => rfl, fun u => hkeep_dichot (emb u) (orderEmbOfFin_mem keep rfl u), ?_⟩
  · intro t
    rw [Finset.range_orderEmbOfFin]
    simp [keep]
  · intro ℓ u0 hcut
    change delElemPerm q (S.perm (idx u0)) = delElemPerm q (S.perm ℓ)
    have hle : ℓ ≤ idx u0 := by
      dsimp only [idx]
      split_ifs with hu0
      · have hnot : ¬ ((emb ⟨u0.val, hu0⟩).val < ℓ.val) := by
          intro hlt
          have := (hcut ⟨u0.val, hu0⟩).mpr hlt
          simp at this
        change ℓ.val ≤ (emb ⟨u0.val, hu0⟩).val
        omega
      · change ℓ.val ≤ S.N; omega
    refine hconst ℓ (idx u0) hle ?_
    intro r hr1 hr2 hrk
    have : r ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hrk
    obtain ⟨v, hv⟩ := this
    have hv_lt : v.val < u0.val := by
      dsimp only [idx] at hr2
      split_ifs at hr2 with hu0
      · by_contra hge; push Not at hge
        have := emb.monotone (show (⟨u0.val, hu0⟩ : Fin N') ≤ v from hge)
        rw [hv] at this
        have : (emb ⟨u0.val, hu0⟩).val ≤ r.val := this
        simp at hr2; omega
      · have := v.isLt; omega
    have := (hcut v).mp hv_lt
    rw [hv] at this
    omega


/-! ## Section B: Proposition 5 of Ábrego et al. (2007) -/

/-- Discrete IVT on a subinterval `[a, b]` going up by at most 1 per step. -/
private theorem first_crossing_up_ivl {N : ℕ} (f : Fin (N + 1) → ℕ)
    (hstep : ∀ t : Fin N, f t.succ ≤ f t.castSucc + 1)
    {a b k : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    (ha : f ⟨a, by omega⟩ ≤ k) (hb : k < f ⟨b, by omega⟩) :
    ∃ t : Fin N, a ≤ t.val ∧ t.val < b ∧ f t.castSucc = k ∧ f t.succ = k + 1 := by
  let g : Fin (b - a + 1) → ℕ := fun i => f ⟨a + i.val, by omega⟩
  have hg_step : ∀ t : Fin (b - a), g t.succ ≤ g t.castSucc + 1 := by
    intro t
    have h := hstep ⟨a + t.val, by omega⟩
    have hcast : (⟨a + t.val, by omega⟩ : Fin N).castSucc = ⟨a + t.val, by omega⟩ := rfl
    have hsucc : (⟨a + t.val, by omega⟩ : Fin N).succ = ⟨a + (t.val + 1), by omega⟩ := by
      ext; simp; omega
    rw [hcast, hsucc] at h
    exact h
  have hg0 : g ⟨0, by omega⟩ ≤ k := by simpa [g] using ha
  have hgN : k < g ⟨b - a, by omega⟩ := by
    have heq : (⟨a + (b - a), by omega⟩ : Fin (N + 1)) = ⟨b, by omega⟩ := by ext; simp; omega
    simpa [g, heq] using hb
  obtain ⟨u, hu1, hu2, _⟩ := first_crossing_up g hg_step hg0 hgN
  refine ⟨⟨a + u.val, by omega⟩, by simp, by simp; omega, ?_, ?_⟩
  · exact hu1
  · have hsucc : (⟨a + u.val, by omega⟩ : Fin N).succ = ⟨a + (u.val + 1), by omega⟩ := by
      ext; simp; omega
    rw [hsucc]
    exact hu2

/-- Discrete IVT on a subinterval `[a, b]` going down by at most 1 per step. -/
private theorem first_crossing_down_ivl {N : ℕ} (f : Fin (N + 1) → ℕ)
    (hstep : ∀ t : Fin N, f t.castSucc ≤ f t.succ + 1)
    {a b k : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    (ha : k < f ⟨a, by omega⟩) (hb : f ⟨b, by omega⟩ ≤ k) :
    ∃ t : Fin N, a ≤ t.val ∧ t.val < b ∧ f t.castSucc = k + 1 ∧ f t.succ = k := by
  let g : Fin (b - a + 1) → ℕ := fun i => f ⟨a + i.val, by omega⟩
  have hg_step : ∀ t : Fin (b - a), g t.castSucc ≤ g t.succ + 1 := by
    intro t
    have h := hstep ⟨a + t.val, by omega⟩
    have hcast : (⟨a + t.val, by omega⟩ : Fin N).castSucc = ⟨a + t.val, by omega⟩ := rfl
    have hsucc : (⟨a + t.val, by omega⟩ : Fin N).succ = ⟨a + (t.val + 1), by omega⟩ := by
      ext; simp; omega
    rw [hcast, hsucc] at h
    exact h
  have hg0 : k < g ⟨0, by omega⟩ := by simpa [g] using ha
  have hgN : g ⟨b - a, by omega⟩ ≤ k := by
    have heq : (⟨a + (b - a), by omega⟩ : Fin (N + 1)) = ⟨b, by omega⟩ := by ext; simp; omega
    simpa [g, heq] using hb
  obtain ⟨u, hu1, hu2⟩ := first_crossing_down g hg_step hg0 hgN
  refine ⟨⟨a + u.val, by omega⟩, by simp, by simp; omega, ?_, ?_⟩
  · exact hu1
  · have hsucc : (⟨a + u.val, by omega⟩ : Fin N).succ = ⟨a + (u.val + 1), by omega⟩ := by
      ext; simp; omega
    rw [hsucc]
    exact hu2

/-- Proposition 5 of Ábrego et al. (2007):
for any `S : HalfPeriod m`, `s ≤ t ≤ S.N`, `1 ≤ k`, and `2 * k ≤ m`,
`3 * k ≤ m + S.chIvl 0 s (k - 1) + S.chIvl s t (m - 1 - k) + S.chIvl t S.N (k - 1)`. -/
public theorem prop5 {m : ℕ} (S : HalfPeriod m) {s t : Fin (S.N + 1)} (hst : s ≤ t)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ m) :
    3 * k ≤ m + S.chIvl 0 s.val (k - 1) + S.chIvl s.val t.val (m - 1 - k) +
      S.chIvl t.val S.N (k - 1) := by
  classical
  have hstep_up (x : Fin m) : ∀ u : Fin S.N,
      (S.pos u.succ x).val ≤ (S.pos u.castSucc x).val + 1 := by
    intro u
    rw [S.pos_step u]
    let c : Fin m := ⟨S.col u, by have := S.hcol u; omega⟩
    let c1 : Fin m := ⟨S.col u + 1, S.hcol u⟩
    by_cases h1 : S.pos u.castSucc x = c
    · rw [h1, Equiv.swap_apply_left]
    · by_cases h2 : S.pos u.castSucc x = c1
      · rw [h2, Equiv.swap_apply_right]; simp [c1]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; omega
  have hstep_down (x : Fin m) : ∀ u : Fin S.N,
      (S.pos u.castSucc x).val ≤ (S.pos u.succ x).val + 1 := by
    intro u
    rw [S.pos_step u]
    let c : Fin m := ⟨S.col u, by have := S.hcol u; omega⟩
    let c1 : Fin m := ⟨S.col u + 1, S.hcol u⟩
    by_cases h1 : S.pos u.castSucc x = c
    · rw [h1, Equiv.swap_apply_left]; simp [c]; omega
    · by_cases h2 : S.pos u.castSucc x = c1
      · rw [h2, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; omega
  have hmove_right {x : Fin m} {u : Fin S.N} {r : ℕ}
      (h1 : (S.pos u.castSucc x).val = r) (h2 : (S.pos u.succ x).val = r + 1) :
      S.col u = r ∧ S.perm u.castSucc ⟨r, by omega⟩ = x := by
    let c : Fin m := ⟨S.col u, by have := S.hcol u; omega⟩
    let c1 : Fin m := ⟨S.col u + 1, S.hcol u⟩
    have hst' := S.pos_step u x; dsimp only at hst'
    by_cases heq1 : S.pos u.castSucc x = c
    · have hcol : S.col u = r := by
        have := congrArg Fin.val heq1; simp [c, h1] at this; exact this.symm
      refine ⟨hcol, ?_⟩
      have : (⟨r, by omega⟩ : Fin m) = S.pos u.castSucc x := Fin.ext h1.symm
      rw [this, pos, Equiv.apply_symm_apply]
    · by_cases heq2 : S.pos u.castSucc x = c1
      · rw [heq2, Equiv.swap_apply_right] at hst'
        have : (S.pos u.succ x).val = S.col u := by rw [hst']
        have : (S.pos u.castSucc x).val = S.col u + 1 := by rw [heq2]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne heq1 heq2] at hst'
        rw [hst'] at h2; omega
  have hmove_left {x : Fin m} {u : Fin S.N} {r : ℕ}
      (h1 : (S.pos u.castSucc x).val = r + 1) (h2 : (S.pos u.succ x).val = r) :
      S.col u = r ∧ S.perm u.castSucc ⟨r + 1, by omega⟩ = x := by
    let c : Fin m := ⟨S.col u, by have := S.hcol u; omega⟩
    let c1 : Fin m := ⟨S.col u + 1, S.hcol u⟩
    have hst' := S.pos_step u x; dsimp only at hst'
    by_cases heq1 : S.pos u.castSucc x = c
    · rw [heq1, Equiv.swap_apply_left] at hst'
      have : (S.pos u.succ x).val = S.col u + 1 := by rw [hst']
      have : (S.pos u.castSucc x).val = S.col u := by rw [heq1]
      omega
    · by_cases heq2 : S.pos u.castSucc x = c1
      · have hcol : S.col u = r := by
          have := congrArg Fin.val heq2; simp [c1, h1] at this; omega
        refine ⟨hcol, ?_⟩
        have : (⟨r + 1, by omega⟩ : Fin m) = S.pos u.castSucc x := Fin.ext h1.symm
        rw [this, pos, Equiv.apply_symm_apply]
      · rw [Equiv.swap_apply_of_ne_of_ne heq1 heq2] at hst'
        rw [hst'] at h2; omega
  have hNpos : 0 < S.N := by
    have h1 := S.N_eq_choose
    have hm : 2 ≤ m := by omega
    have h2 := Nat.choose_le_choose 2 hm
    norm_num at h2
    omega
  -- Define U and V
  let U : Finset (Fin m) := univ.filter (fun x => x.val < k ∧ k ≤ (S.pos s x).val)
  let V : Finset (Fin m) := univ.filter (fun x => m - k ≤ x.val ∧ m - k ≤ (S.pos s x).val)
  -- Step 1: |U| ≤ chIvl 0 s (k - 1)
  have hU_le : U.card ≤ S.chIvl 0 s.val (k - 1) := by
    have hex : ∀ x ∈ U, ∃ u : Fin S.N,
        0 ≤ u.val ∧ u.val < s.val ∧ S.col u = k - 1 ∧ S.perm u.castSucc ⟨k - 1, by omega⟩ = x := by
      intro x hx
      simp only [U, mem_filter, mem_univ, true_and] at hx
      have h0 : (S.pos ⟨0, by omega⟩ x).val ≤ k - 1 := by rw [S.pos_start]; omega
      have hs : k - 1 < (S.pos ⟨s.val, by omega⟩ x).val := by
        have : (⟨s.val, by omega⟩ : Fin (S.N + 1)) = s := Fin.ext rfl
        rw [this]; omega
      obtain ⟨u, hu1, hu2, hc1, hc2⟩ :=
        first_crossing_up_ivl (fun i => (S.pos i x).val) (hstep_up x) (Nat.zero_le _) (by omega) h0 hs
      obtain ⟨hcol, hperm⟩ := hmove_right hc1 hc2
      exact ⟨u, hu1, hu2, hcol, hperm⟩
    have hmap : ∀ x : Fin m, ∃ u : Fin S.N,
        x ∈ U → 0 ≤ u.val ∧ u.val < s.val ∧ S.col u = k - 1 ∧ S.perm u.castSucc ⟨k - 1, by omega⟩ = x := by
      intro x
      by_cases hx : x ∈ U
      · obtain ⟨u, hu⟩ := hex x hx; exact ⟨u, fun _ => hu⟩
      · exact ⟨⟨0, hNpos⟩, fun h => (hx h).elim⟩
    choose g hg using hmap
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      obtain ⟨h1, h2, h3, _⟩ := hg x hx
      exact mem_filter.mpr ⟨mem_univ _, h1, h2, h3⟩
    · intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_coe] at hx1 hx2
      have h1 := (hg x1 hx1).2.2.2
      have h2 := (hg x2 hx2).2.2.2
      rw [heq] at h1
      exact h1.symm.trans h2
  -- Step 2: |V| ≤ chIvl s t (m - 1 - k) + chIvl t N (k - 1)
  let V1 : Finset (Fin m) := V.filter (fun x => (S.pos t x).val < m - k)
  let V2 : Finset (Fin m) := V.filter (fun x => ¬ ((S.pos t x).val < m - k))
  have hV_part : V.card = V1.card + V2.card :=
    (Finset.card_filter_add_card_filter_not (s := V) (fun x => (S.pos t x).val < m - k)).symm
  have hV1_le : V1.card ≤ S.chIvl s.val t.val (m - 1 - k) := by
    have hex : ∀ x ∈ V1, ∃ u : Fin S.N,
        s.val ≤ u.val ∧ u.val < t.val ∧ S.col u = m - 1 - k ∧
        S.perm u.castSucc ⟨m - 1 - k + 1, by omega⟩ = x := by
      intro x hx
      simp only [V1, V, mem_filter, mem_univ, true_and] at hx
      have hs : m - 1 - k < (S.pos ⟨s.val, by omega⟩ x).val := by
        have : (⟨s.val, by omega⟩ : Fin (S.N + 1)) = s := Fin.ext rfl
        rw [this]; omega
      have ht' : (S.pos ⟨t.val, by omega⟩ x).val ≤ m - 1 - k := by
        have : (⟨t.val, by omega⟩ : Fin (S.N + 1)) = t := Fin.ext rfl
        rw [this]; omega
      obtain ⟨u, hu1, hu2, hc1, hc2⟩ :=
        first_crossing_down_ivl (fun i => (S.pos i x).val) (hstep_down x) hst (by omega) hs ht'
      obtain ⟨hcol, hperm⟩ := hmove_left hc1 hc2
      exact ⟨u, hu1, hu2, hcol, hperm⟩
    have hmap : ∀ x : Fin m, ∃ u : Fin S.N,
        x ∈ V1 → s.val ≤ u.val ∧ u.val < t.val ∧ S.col u = m - 1 - k ∧
        S.perm u.castSucc ⟨m - 1 - k + 1, by omega⟩ = x := by
      intro x
      by_cases hx : x ∈ V1
      · obtain ⟨u, hu⟩ := hex x hx; exact ⟨u, fun _ => hu⟩
      · exact ⟨⟨0, hNpos⟩, fun h => (hx h).elim⟩
    choose g hg using hmap
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      obtain ⟨h1, h2, h3, _⟩ := hg x hx
      exact mem_filter.mpr ⟨mem_univ _, h1, h2, h3⟩
    · intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_coe] at hx1 hx2
      have h1 := (hg x1 hx1).2.2.2
      have h2 := (hg x2 hx2).2.2.2
      rw [heq] at h1
      exact h1.symm.trans h2
  have hV2_le : V2.card ≤ S.chIvl t.val S.N (k - 1) := by
    have hex : ∀ x ∈ V2, ∃ u : Fin S.N,
        t.val ≤ u.val ∧ u.val < S.N ∧ S.col u = k - 1 ∧
        S.perm u.castSucc ⟨k - 1 + 1, by omega⟩ = x := by
      intro x hx
      simp only [V2, V, mem_filter, mem_univ, true_and, not_lt] at hx
      have ht' : k - 1 < (S.pos ⟨t.val, by omega⟩ x).val := by
        have : (⟨t.val, by omega⟩ : Fin (S.N + 1)) = t := Fin.ext rfl
        rw [this]; omega
      have hN : (S.pos ⟨S.N, by omega⟩ x).val ≤ k - 1 := by
        rw [S.pos_end]; simp [Fin.rev]; omega
      obtain ⟨u, hu1, hu2, hc1, hc2⟩ :=
        first_crossing_down_ivl (fun i => (S.pos i x).val) (hstep_down x) (by omega) le_rfl ht' hN
      obtain ⟨hcol, hperm⟩ := hmove_left hc1 hc2
      exact ⟨u, hu1, hu2, hcol, hperm⟩
    have hmap : ∀ x : Fin m, ∃ u : Fin S.N,
        x ∈ V2 → t.val ≤ u.val ∧ u.val < S.N ∧ S.col u = k - 1 ∧
        S.perm u.castSucc ⟨k - 1 + 1, by omega⟩ = x := by
      intro x
      by_cases hx : x ∈ V2
      · obtain ⟨u, hu⟩ := hex x hx; exact ⟨u, fun _ => hu⟩
      · exact ⟨⟨0, hNpos⟩, fun h => (hx h).elim⟩
    choose g hg using hmap
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      obtain ⟨h1, h2, h3, _⟩ := hg x hx
      exact mem_filter.mpr ⟨mem_univ _, h1, h2, h3⟩
    · intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_coe] at hx1 hx2
      have h1 := (hg x1 hx1).2.2.2
      have h2 := (hg x2 hx2).2.2.2
      rw [heq] at h1
      exact h1.symm.trans h2
  -- Step 3: 3 * k ≤ m + |U| + |V|
  have hUV : 3 * k ≤ m + U.card + V.card := by
    let A0 : Finset (Fin m) := univ.filter (fun x => x.val < k)
    let B0 : Finset (Fin m) := univ.filter (fun x => m - k ≤ x.val)
    let As : Finset (Fin m) := univ.filter (fun x => (S.pos s x).val < k)
    let Mid : Finset (Fin m) := univ.filter (fun x => k ≤ (S.pos s x).val ∧ (S.pos s x).val < m - k)
    have hA0_card : A0.card = k := by
      have : A0.card = (range k).card := by
        refine Finset.card_bij (fun (x : Fin m) _ => x.val) ?_ ?_ ?_
        · intro x hx; simp only [A0, mem_filter, mem_univ, true_and] at hx; exact mem_range.mpr hx
        · intro x1 _ x2 _ h; exact Fin.ext h
        · intro i hi; exact ⟨⟨i, by rw [mem_range] at hi; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩
      rw [this, Finset.card_range]
    have hB0_card : B0.card = k := by
      have : B0.card = (range k).card := by
        refine Finset.card_bij (fun (x : Fin m) _ => x.val - (m - k)) ?_ ?_ ?_
        · intro x hx; simp only [B0, mem_filter, mem_univ, true_and] at hx; rw [mem_range]; have := x.isLt; omega
        · intro x1 hx1 x2 hx2 h; simp only [B0, mem_filter, mem_univ, true_and] at hx1 hx2; ext; omega
        · intro i hi; rw [mem_range] at hi
          exact ⟨⟨m - k + i, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩, by simp⟩
      rw [this, Finset.card_range]
    have hAs_card : As.card = k := by
      have : As.card = A0.card := by
        refine Finset.card_bij (fun x _ => S.pos s x) ?_ ?_ ?_
        · intro x hx; simp only [As, A0, mem_filter, mem_univ, true_and] at hx ⊢; exact hx
        · intro x1 _ x2 _ h; exact (S.perm s).symm.injective h
        · intro y hy; simp only [A0, mem_filter, mem_univ, true_and] at hy
          refine ⟨S.perm s y, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;>
            simp [pos, hy]
      rw [this, hA0_card]
    have hMid_card : Mid.card = m - 2 * k := by
      have : Mid.card = (range (m - 2 * k)).card := by
        refine Finset.card_bij (fun (x : Fin m) _ => (S.pos s x).val - k) ?_ ?_ ?_
        · intro x hx; simp only [Mid, mem_filter, mem_univ, true_and] at hx; rw [mem_range]; omega
        · intro x1 hx1 x2 hx2 h
          simp only [Mid, mem_filter, mem_univ, true_and] at hx1 hx2
          exact (S.perm s).symm.injective (Fin.ext (by unfold pos at hx1 hx2 h; omega))
        · intro i hi; rw [mem_range] at hi
          refine ⟨S.perm s ⟨k + i, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · simp [pos]; omega
          · simp [pos]
      rw [this, Finset.card_range]
    -- Count: (A0 ∩ As) and (B0 ∩ As) are disjoint subsets of As
    have hdisj_AB : Disjoint (A0 ∩ As) (B0 ∩ As) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [mem_inter, A0, B0, mem_filter] at h1 h2
      omega
    have hsub_As : (A0 ∩ As) ∪ (B0 ∩ As) ⊆ As := by
      intro x hx
      rcases mem_union.mp hx with h | h <;> exact (mem_inter.mp h).2
    have hAB_le_As : (A0 ∩ As).card + (B0 ∩ As).card ≤ k := by
      rw [← card_union_of_disjoint hdisj_AB, ← hAs_card]
      exact Finset.card_le_card hsub_As
    have hA0_split : (A0 ∩ As).card + U.card = k := by
      have hdisj : Disjoint (A0 ∩ As) U := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [mem_inter, A0, As, U, mem_filter] at h1 h2; omega
      have hunion : (A0 ∩ As) ∪ U = A0 := by
        ext x; simp only [mem_union, mem_inter, A0, As, U, mem_filter, mem_univ, true_and]; omega
      rw [← card_union_of_disjoint hdisj, hunion, hA0_card]
    have hB0_sub : B0 ⊆ (B0 ∩ As) ∪ Mid ∪ V := by
      intro x hx
      simp only [mem_union, mem_inter, B0, As, Mid, V, mem_filter, mem_univ, true_and] at hx ⊢
      by_cases h1 : (S.pos s x).val < k
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · by_cases h2 : (S.pos s x).val < m - k
        · exact Or.inl (Or.inr ⟨by omega, h2⟩)
        · exact Or.inr ⟨hx, by omega⟩
    have hB0_le : k ≤ (B0 ∩ As).card + (m - 2 * k) + V.card := by
      calc k = B0.card := hB0_card.symm
        _ ≤ ((B0 ∩ As) ∪ Mid ∪ V).card := Finset.card_le_card hB0_sub
        _ ≤ ((B0 ∩ As) ∪ Mid).card + V.card := Finset.card_union_le _ _
        _ ≤ (B0 ∩ As).card + Mid.card + V.card := by linarith [Finset.card_union_le (B0 ∩ As) Mid]
        _ = (B0 ∩ As).card + (m - 2 * k) + V.card := by rw [hMid_card]
    omega
  omega

end LeapsInBounds.Proofs.RectilinearCrossingKEdge.HalfPeriod

/-! ## Section C: Column-list builders, minimality, Operations 2 & 3, and Lemma 4 -/

namespace LeapsInBounds.Proofs.RectilinearCrossingKEdge.HalfPeriod

open RectilinearCrossing RectilinearCrossingKEdge Finset

/-- Apply a list of adjacent-transposition columns to a permutation `π`. -/
private def applyCols {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ → Equiv.Perm (Fin n)
  | [] => π
  | c :: cs =>
    if hc : c + 1 < n then
      applyCols ((Equiv.swap ⟨c, by omega⟩ ⟨c + 1, hc⟩).trans π) cs
    else π

/-- Validity of a list of swap columns starting from permutation `π`. -/
private def ValidCols {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ → Prop
  | [] => True
  | c :: cs =>
    ∃ hc : c + 1 < n,
      π ⟨c, by omega⟩ < π ⟨c + 1, hc⟩ ∧
      ValidCols ((Equiv.swap ⟨c, by omega⟩ ⟨c + 1, hc⟩).trans π) cs

private theorem applyCols_append {n : ℕ} (π : Equiv.Perm (Fin n)) (cs1 cs2 : List ℕ)
    (h1 : ValidCols π cs1) :
    applyCols π (cs1 ++ cs2) = applyCols (applyCols π cs1) cs2 := by
  induction cs1 generalizing π with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc, _, hrest⟩ := h1
    simp only [List.cons_append, applyCols, hc, ↓reduceDIte]
    exact ih _ hrest

private theorem validCols_append {n : ℕ} (π : Equiv.Perm (Fin n)) (cs1 cs2 : List ℕ) :
    ValidCols π (cs1 ++ cs2) ↔ ValidCols π cs1 ∧ ValidCols (applyCols π cs1) cs2 := by
  induction cs1 generalizing π with
  | nil => simp [ValidCols, applyCols]
  | cons c cs ih =>
    constructor
    · rintro ⟨hc, hlt, hrest⟩
      change ValidCols _ (cs ++ cs2) at hrest
      rw [ih] at hrest
      exact ⟨⟨hc, hlt, hrest.1⟩, by simpa [applyCols, hc] using hrest.2⟩
    · rintro ⟨⟨hc, hlt, h1⟩, h2⟩
      refine ⟨hc, hlt, (ih _).mpr ⟨h1, ?_⟩⟩
      simpa [applyCols, hc] using h2

private theorem validCols_take_step {n : ℕ} (π : Equiv.Perm (Fin n)) (cs : List ℕ)
    (hvalid : ValidCols π cs) (t : Fin cs.length) :
    ∃ hc : cs[t.val] + 1 < n,
      applyCols π (cs.take t.val) ⟨cs[t.val], by omega⟩ <
        applyCols π (cs.take t.val) ⟨cs[t.val] + 1, hc⟩ ∧
      applyCols π (cs.take (t.val + 1)) =
        (Equiv.swap ⟨cs[t.val], by omega⟩ ⟨cs[t.val] + 1, hc⟩).trans (applyCols π (cs.take t.val)) := by
  induction cs generalizing π with
  | nil => exact Fin.elim0 t
  | cons c cs ih =>
    obtain ⟨hc, hlt, hrest⟩ := hvalid
    rcases t with ⟨k, hk⟩
    cases k with
    | zero =>
      refine ⟨hc, ?_, ?_⟩
      · simpa [applyCols] using hlt
      · simp [applyCols, hc]
    | succ k =>
      have hk' : k < cs.length := by simp at hk; omega
      obtain ⟨hc', hlt', hstep'⟩ := ih _ hrest ⟨k, hk'⟩
      refine ⟨hc', ?_, ?_⟩
      · simpa [List.take_succ_cons, applyCols, hc] using hlt'
      · simpa [List.take_succ_cons, applyCols, hc] using hstep'

/-- Construct a `HalfPeriod n` from a valid list of swap columns reversing `Equiv.refl (Fin n)`. -/
private def ofCols {n : ℕ} (cs : List ℕ) (hvalid : ValidCols (Equiv.refl (Fin n)) cs)
    (hend : ∀ i : Fin n, applyCols (Equiv.refl (Fin n)) cs i = Fin.rev i) : HalfPeriod n where
  N := cs.length
  perm := fun t => applyCols (Equiv.refl (Fin n)) (cs.take t.val)
  col := fun t => cs[t.val]
  hcol := fun t => (validCols_take_step _ cs hvalid t).1
  hstart := rfl
  hend := fun i => by simpa [List.take_length] using hend i
  hstep := fun t => by
    obtain ⟨_, hlt, hst⟩ := validCols_take_step _ cs hvalid t
    exact ⟨hlt, hst⟩

private theorem ch_ofCols {n : ℕ} (cs : List ℕ) (hvalid : ValidCols (Equiv.refl (Fin n)) cs)
    (hend : ∀ i : Fin n, applyCols (Equiv.refl (Fin n)) cs i = Fin.rev i) (c : ℕ) :
    (ofCols cs hvalid hend).ch c = cs.count c := by
  unfold ch ofCols
  dsimp only
  rw [List.count_eq_length_filter]
  have hlen : (cs.filter (· == c)).length =
      (Finset.univ.filter (fun t : Fin cs.length => cs[t.val] = c)).card := by
    clear hvalid hend
    induction cs with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons]
      have hcard : (Finset.univ.filter (fun t : Fin (a :: l).length => (a :: l)[t.val] = c)).card =
          (if a = c then 1 else 0) +
          (Finset.univ.filter (fun t : Fin l.length => l[t.val] = c)).card := by
        let s0 : Finset (Fin (l.length + 1)) :=
          Finset.univ.filter (fun t => (a :: l)[t.val] = c ∧ t.val = 0)
        let s1 : Finset (Fin (l.length + 1)) :=
          Finset.univ.filter (fun t => (a :: l)[t.val] = c ∧ t.val ≠ 0)
        have hdisj : Disjoint s0 s1 := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [s0, s1, mem_filter] at h1 h2; exact h2.2.2 h1.2.2
        have hunion : s0 ∪ s1 = Finset.univ.filter (fun t : Fin (l.length + 1) => (a :: l)[t.val] = c) := by
          ext t; simp only [mem_union, s0, s1, mem_filter, mem_univ, true_and]; tauto
        change (Finset.univ.filter (fun t : Fin (l.length + 1) => (a :: l)[t.val] = c)).card = _
        rw [← hunion, card_union_of_disjoint hdisj]
        congr 1
        · by_cases hac : a = c
          · simp only [hac, ↓reduceIte]
            have : s0 = {⟨0, Nat.zero_lt_succ _⟩} := by
              ext t; simp only [s0, mem_filter, mem_univ, true_and, mem_singleton]
              constructor
              · rintro ⟨_, h0⟩; exact Fin.ext h0
              · rintro rfl; exact ⟨by simp [hac], rfl⟩
            rw [this, card_singleton]
          · simp only [hac, ↓reduceIte]
            have : s0 = ∅ := by
              ext t; simp only [s0, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
              rintro ⟨h1, h0⟩; simp [h0] at h1; exact hac h1
            rw [this, card_empty]
        · refine Finset.card_bij (fun (t : Fin (l.length + 1)) ht =>
              (⟨t.val - 1, by have := (mem_filter.mp ht).2.2; omega⟩ : Fin l.length)) ?_ ?_ ?_
          · intro t ht
            simp only [s1, mem_filter, mem_univ, true_and] at ht ⊢
            rcases t with ⟨k, hk⟩
            cases k with
            | zero => exact (ht.2 rfl).elim
            | succ k => simpa using ht.1
          · intro t1 ht1 t2 ht2 heq
            simp only [s1, mem_filter, mem_univ, true_and] at ht1 ht2
            have := congrArg Fin.val heq; simp at this; ext; omega
          · intro u hu
            simp only [mem_filter, mem_univ, true_and] at hu
            refine ⟨u.succ, mem_filter.mpr ⟨mem_univ _, by simpa using hu, by simp⟩, ?_⟩
            ext; simp
      rw [hcard, ← ih]
      by_cases hac : a = c <;> simp [hac, add_comm]
  exact hlen.symm

/-- Extract a sublist of columns `a .. b - 1` from a `HalfPeriod n`. -/
private def sliceCols {n : ℕ} (S : HalfPeriod n) (a b : ℕ) (hb : b ≤ S.N) : List ℕ :=
  (List.range' a (b - a)).attach.map fun ⟨i, hi⟩ =>
    S.col ⟨i, by rw [List.mem_range'] at hi; omega⟩

private theorem sliceCols_valid_and_apply {n : ℕ} (S : HalfPeriod n) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ S.N) :
    ValidCols (S.perm ⟨a, by omega⟩) (sliceCols S a b hb) ∧
    applyCols (S.perm ⟨a, by omega⟩) (sliceCols S a b hb) = S.perm ⟨b, by omega⟩ := by
  suffices ∀ d a b : ℕ, (hd : a + d = b) → (hb : b ≤ S.N) →
      ValidCols (S.perm ⟨a, by omega⟩) (sliceCols S a b hb) ∧
      applyCols (S.perm ⟨a, by omega⟩) (sliceCols S a b hb) = S.perm ⟨b, by omega⟩ by
    exact this (b - a) a b (by omega) hb
  intro d
  induction d with
  | zero =>
    intro a b hd hb
    have hba : b = a := by omega
    subst hba
    have hempty : sliceCols S b b hb = [] := by simp [sliceCols]
    rw [hempty]
    exact ⟨trivial, rfl⟩
  | succ d ih =>
    intro a b hd hb
    have hslice : sliceCols S a b hb =
        S.col ⟨a, by omega⟩ :: sliceCols S (a + 1) b hb := by
      unfold sliceCols
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.getElem_map, List.getElem_attach, List.getElem_range', List.getElem_cons_succ]
          congr 1; ext; simp; omega
    rw [hslice]
    have hst := S.hstep ⟨a, by omega⟩
    have hcast : (⟨a, by omega⟩ : Fin S.N).castSucc = ⟨a, by omega⟩ := rfl
    have hsucc : (⟨a, by omega⟩ : Fin S.N).succ = ⟨a + 1, by omega⟩ := rfl
    rw [hcast, hsucc] at hst
    have hih := ih (a + 1) b (by omega) hb
    constructor
    · refine ⟨S.hcol ⟨a, by omega⟩, hst.1, ?_⟩
      rw [← hst.2]
      exact hih.1
    · simp only [applyCols, S.hcol ⟨a, by omega⟩, ↓reduceDIte]
      rw [← hst.2, hih.2]

private theorem count_sliceCols {n : ℕ} (S : HalfPeriod n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ S.N) (c : ℕ) :
    (sliceCols S a b hb).count c = S.chIvl a b c := by
  unfold sliceCols chIvl
  rw [List.count_eq_length_filter]
  have hcard : (((List.range' a (b - a)).attach.map fun ⟨i, hi⟩ =>
      S.col ⟨i, by rw [List.mem_range'] at hi; omega⟩).filter (· == c)).length =
      (Finset.univ.filter (fun t : Fin S.N => a ≤ t.val ∧ t.val < b ∧ S.col t = c)).card := by
    let s : List ℕ := (List.range' a (b - a)).filter (fun i =>
      if h : i < S.N then S.col ⟨i, h⟩ == c else false)
    have hlen_eq : (((List.range' a (b - a)).attach.map fun ⟨i, hi⟩ =>
        S.col ⟨i, by rw [List.mem_range'] at hi; omega⟩).filter (· == c)).length = s.length := by
      dsimp only [s]
      suffices ∀ (l : List ℕ) (hl : ∀ i ∈ l, i < S.N),
          ((l.attach.map fun ⟨i, hi⟩ => S.col ⟨i, hl i hi⟩).filter (· == c)).length =
          (l.filter (fun i => if h : i < S.N then S.col ⟨i, h⟩ == c else false)).length by
        exact this (List.range' a (b - a)) (fun i hi => by rw [List.mem_range'] at hi; omega)
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hx : x < S.N := hl x (by simp)
        have hxs : ∀ i ∈ xs, i < S.N := fun i hi => hl i (by simp [hi])
        simp only [List.attach_cons, List.map_cons, List.filter_cons, hx, ↓reduceDIte]
        have hmap : List.map (fun y : { y // y ∈ x :: xs } => S.col ⟨y.val, hl y.val y.property⟩)
            (List.map (fun y : { y // y ∈ xs } => ⟨y.val, List.mem_cons_of_mem _ y.property⟩) xs.attach) =
            List.map (fun y : { y // y ∈ xs } => S.col ⟨y.val, hxs y.val y.property⟩) xs.attach := by
          rw [List.map_map]; rfl
        rw [hmap]
        by_cases hxc : (S.col ⟨x, hx⟩ == c) = true <;> simp [hxc, ih hxs]
    rw [hlen_eq]
    have hnodup : s.Nodup := (List.nodup_range' (s := a) (n := b - a) (step := 1) (by decide)).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun i hi => (⟨i, by
        rw [List.mem_toFinset] at hi
        simp only [s, List.mem_filter, List.mem_range'] at hi
        omega⟩ : Fin S.N)) ?_ ?_ ?_
    · intro i hi
      rw [List.mem_toFinset] at hi
      simp only [s, List.mem_filter, List.mem_range'] at hi
      obtain ⟨⟨k, hk, hki⟩, hcol⟩ := hi
      have hiN : i < S.N := by omega
      simp only [hiN, ↓reduceDIte, beq_iff_eq] at hcol
      exact mem_filter.mpr ⟨mem_univ _, by simp; omega, by simp; omega, hcol⟩
    · intro i1 _ i2 _ heq
      exact congrArg Fin.val heq
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      refine ⟨t.val, ?_, Fin.ext rfl⟩
      rw [List.mem_toFinset]
      simp only [s, List.mem_filter, List.mem_range', t.isLt, ↓reduceDIte, beq_iff_eq]
      exact ⟨⟨t.val - a, by omega, by omega⟩, ht.2.2⟩
  exact hcard

/-- Lift a permutation `π : Equiv.Perm (Fin m)` to `Fin (m + 1)` by fixing element `q` at `Fin.last m`. -/
private def liftAtLast {m : ℕ} (q : Fin (m + 1)) (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases q (fun i => q.succAbove (π i))
  invFun := fun x => if h : x = q then Fin.last m else (π.symm (predSkip q x h)).castSucc
  left_inv := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      have hne : q.succAbove (π j) ≠ q := Fin.succAbove_ne q (π j)
      simp [hne, predSkip_succAbove]
  right_inv := fun x => by
    by_cases h : x = q
    · simp [h]
    · simp [h, succAbove_predSkip]

private theorem liftAtLast_castSucc {m : ℕ} (q : Fin (m + 1)) (π : Equiv.Perm (Fin m)) (i : Fin m) :
    liftAtLast q π i.castSucc = q.succAbove (π i) := by
  simp [liftAtLast]

private theorem liftAtLast_last {m : ℕ} (q : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    liftAtLast q π (Fin.last m) = q := by
  simp [liftAtLast]

private theorem liftAtLast_refl_last {m : ℕ} :
    liftAtLast (Fin.last m) (Equiv.refl (Fin m)) = Equiv.refl (Fin (m + 1)) := by
  apply Equiv.ext; intro i
  refine Fin.lastCases ?_ ?_ i
  · simp [liftAtLast]
  · intro j
    rw [liftAtLast_castSucc]
    simp [Fin.succAbove_last]

private theorem liftAtLast_rev_zero {m : ℕ} (i : Fin (m + 1)) :
    liftAtLast 0 Fin.revPerm i = Fin.rev i := by
  refine Fin.lastCases ?_ ?_ i
  · rw [liftAtLast_last]; ext; simp [Fin.rev]
  · intro j
    rw [liftAtLast_castSucc]
    ext; simp [Fin.rev]; omega

private theorem liftAtLast_swap {m : ℕ} (q : Fin (m + 1)) (π : Equiv.Perm (Fin m))
    {c : ℕ} (hc : c + 1 < m) :
    liftAtLast q ((Equiv.swap ⟨c, by omega⟩ ⟨c + 1, hc⟩).trans π) =
      (Equiv.swap ⟨c, by omega⟩ ⟨c + 1, by omega⟩).trans (liftAtLast q π) := by
  apply Equiv.ext; intro i
  refine Fin.lastCases ?_ ?_ i
  · rw [liftAtLast_last, Equiv.trans_apply]
    have hne1 : Fin.last m ≠ (⟨c, by omega⟩ : Fin (m + 1)) := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hne2 : Fin.last m ≠ (⟨c + 1, by omega⟩ : Fin (m + 1)) := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, liftAtLast_last]
  · intro j
    rw [liftAtLast_castSucc, Equiv.trans_apply, Equiv.trans_apply]
    by_cases hj0 : j = ⟨c, by omega⟩
    · subst hj0
      have hc0 : (⟨c, by omega⟩ : Fin m).castSucc = ⟨c, by omega⟩ := rfl
      have hc1 : (⟨c + 1, hc⟩ : Fin m).castSucc = ⟨c + 1, by omega⟩ := rfl
      rw [Equiv.swap_apply_left, hc0, Equiv.swap_apply_left, ← hc1, liftAtLast_castSucc]
    · by_cases hj1 : j = ⟨c + 1, hc⟩
      · subst hj1
        have hc0 : (⟨c, by omega⟩ : Fin m).castSucc = ⟨c, by omega⟩ := rfl
        have hc1 : (⟨c + 1, hc⟩ : Fin m).castSucc = ⟨c + 1, by omega⟩ := rfl
        rw [Equiv.swap_apply_right, hc1, Equiv.swap_apply_right, ← hc0, liftAtLast_castSucc]
      · have hne0 : j.castSucc ≠ ⟨c, by omega⟩ := fun h => hj0 (Fin.ext (by simpa using congrArg Fin.val h))
        have hne1 : j.castSucc ≠ ⟨c + 1, by omega⟩ := fun h => hj1 (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1, Equiv.swap_apply_of_ne_of_ne hne0 hne1,
          liftAtLast_castSucc]

private theorem validCols_and_applyCols_liftAtLast {m : ℕ} (q : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (cs : List ℕ) (hvalid : ValidCols π cs) :
    ValidCols (liftAtLast q π) cs ∧
    applyCols (liftAtLast q π) cs = liftAtLast q (applyCols π cs) := by
  induction cs generalizing π with
  | nil => simp [ValidCols, applyCols]
  | cons c cs ih =>
    obtain ⟨hc, hlt, hrest⟩ := hvalid
    have hc' : c + 1 < m + 1 := by omega
    have hlt' : liftAtLast q π ⟨c, by omega⟩ < liftAtLast q π ⟨c + 1, hc'⟩ := by
      have h0 : (⟨c, by omega⟩ : Fin (m + 1)) = (⟨c, by omega⟩ : Fin m).castSucc := rfl
      have h1 : (⟨c + 1, hc'⟩ : Fin (m + 1)) = (⟨c + 1, hc⟩ : Fin m).castSucc := rfl
      rw [h0, h1, liftAtLast_castSucc, liftAtLast_castSucc]
      exact Fin.succAbove_lt_succAbove_iff.mpr hlt
    have hsw := liftAtLast_swap q π hc
    have hih := ih _ hrest
    constructor
    · refine ⟨hc', hlt', ?_⟩
      rw [← hsw]
      exact hih.1
    · simp only [applyCols, hc, hc', ↓reduceDIte]
      rw [← hsw]
      exact hih.2

/-- Sweeping `0` right from position `a` to position `m` via `List.range' a (m - a)`. -/
private theorem sweepRight_zero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (a : Fin (m + 1))
    (ha : π a = 0) :
    ValidCols π (List.range' a.val (m - a.val)) ∧
    applyCols π (List.range' a.val (m - a.val)) = liftAtLast 0 (delElemPerm 0 π) := by
  suffices ∀ d : ℕ, ∀ (a : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))),
      a.val + d = m → π a = 0 →
      ValidCols π (List.range' a.val d) ∧
      applyCols π (List.range' a.val d) = liftAtLast 0 (delElemPerm 0 π) by
    exact this (m - a.val) a π (by omega) ha
  intro d
  induction d with
  | zero =>
    intro a π had ha
    have ha_last : a = Fin.last m := Fin.ext (by simp; omega)
    subst ha_last
    simp only [List.range'_zero, ValidCols, applyCols, true_and]
    apply Equiv.ext; intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [liftAtLast_last, ha]
    · intro j
      rw [liftAtLast_castSucc, delElemPerm_apply, succAbove_predSkip]
      have hsymm : π.symm 0 = Fin.last m := by rw [Equiv.symm_apply_eq]; exact ha.symm
      rw [hsymm, Fin.succAbove_last]
  | succ d ih =>
    intro a π had ha
    have hca : a.val + 1 < m + 1 := by omega
    have ha1_ne : π ⟨a.val + 1, hca⟩ ≠ 0 := by
      intro heq
      have := π.injective (heq.trans ha.symm)
      have := congrArg Fin.val this; simp at this
    have hlt : π ⟨a.val, by omega⟩ < π ⟨a.val + 1, hca⟩ := by
      have ha_eq : (⟨a.val, by omega⟩ : Fin (m + 1)) = a := Fin.ext rfl
      rw [ha_eq, ha]
      exact Fin.pos_of_ne_zero ha1_ne
    let π' := (Equiv.swap ⟨a.val, by omega⟩ ⟨a.val + 1, hca⟩).trans π
    have ha' : π' ⟨a.val + 1, hca⟩ = 0 := by
      simp only [π', Equiv.trans_apply, Equiv.swap_apply_right]
      exact ha
    have hdel : delElemPerm 0 π' = delElemPerm 0 π :=
      delElemPerm_swap_involving 0 π hca (Or.inl ha)
    have hih := ih ⟨a.val + 1, hca⟩ π' (by simp; omega) ha'
    rw [List.range'_succ]
    constructor
    · exact ⟨hca, hlt, hih.1⟩
    · simp only [applyCols, hca, ↓reduceDIte]
      rw [hih.2, hdel]

/-- Sweeping `Fin.last m` left from position `b` down to position `a` (`a ≤ b ≤ m`)
via `(List.range' a (b - a)).reverse`. -/
private theorem sweepLeft_last {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) {a b : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) (hb : π ⟨b, by omega⟩ = Fin.last m) :
    ValidCols π (List.range' a (b - a)).reverse ∧
    ∀ i : Fin (m + 1),
      applyCols π (List.range' a (b - a)).reverse i =
        if i.val < a then π i
        else if i.val = a then Fin.last m
        else if i.val ≤ b then π ⟨i.val - 1, by omega⟩
        else π i := by
  suffices ∀ d : ℕ, ∀ (b : ℕ) (π : Equiv.Perm (Fin (m + 1))),
      a + d = b → (hbm' : b ≤ m) → π ⟨b, by omega⟩ = Fin.last m →
      ValidCols π (List.range' a d).reverse ∧
      ∀ i : Fin (m + 1),
        applyCols π (List.range' a d).reverse i =
          if i.val < a then π i
          else if i.val = a then Fin.last m
          else if i.val ≤ b then π ⟨i.val - 1, by omega⟩
          else π i by
    exact this (b - a) b π (by omega) hbm hb
  intro d
  induction d with
  | zero =>
    intro b π had hbm' hb
    have hba : b = a := by omega
    subst hba
    refine ⟨trivial, fun i => ?_⟩
    simp only [List.range'_zero, List.reverse_nil, applyCols]
    split_ifs with h1 h2 h3
    · rfl
    · have : i = ⟨b, by omega⟩ := Fin.ext h2; rw [this, hb]
    · omega
    · rfl
  | succ d ih =>
    intro b π had hbm' hb
    have hrev : (List.range' a (d + 1)).reverse = (a + d) :: (List.range' a d).reverse := by
      rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append]
      simp
    rw [hrev]
    have hcb : a + d + 1 < m + 1 := by omega
    have hlt : π ⟨a + d, by omega⟩ < π ⟨a + d + 1, hcb⟩ := by
      have hbeq : (⟨a + d + 1, hcb⟩ : Fin (m + 1)) = ⟨b, by omega⟩ := Fin.ext (by simp; omega)
      rw [hbeq, hb]
      have hne : π ⟨a + d, by omega⟩ ≠ Fin.last m := by
        intro heq
        have := π.injective (heq.trans hb.symm)
        have := congrArg Fin.val this; simp at this; omega
      exact lt_of_le_of_ne (Fin.le_last _) hne
    let π' := (Equiv.swap ⟨a + d, by omega⟩ ⟨a + d + 1, hcb⟩).trans π
    have hb' : π' ⟨a + d, by omega⟩ = Fin.last m := by
      simp only [π', Equiv.trans_apply, Equiv.swap_apply_left]
      have hbeq : (⟨a + d + 1, hcb⟩ : Fin (m + 1)) = ⟨b, by omega⟩ := Fin.ext (by simp; omega)
      rw [hbeq, hb]
    have hih := ih (a + d) π' rfl (by omega) hb'
    constructor
    · exact ⟨hcb, hlt, hih.1⟩
    · intro i
      simp only [applyCols, hcb, ↓reduceDIte]
      rw [hih.2 i]
      split_ifs with h1 h2 h3 h4 h5
      · simp only [π', Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne] <;>
          (intro h; have := congrArg Fin.val h; simp at this; omega)
      · rfl
      · simp only [π', Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne] <;>
          (intro h; have := congrArg Fin.val h; simp at this; omega)
      · omega
      · have hi_eq : i = ⟨a + d + 1, hcb⟩ := Fin.ext (by simp; omega)
        rw [hi_eq]
        simp only [π', Equiv.trans_apply, Equiv.swap_apply_right]
        rfl
      · simp only [π', Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne] <;>
          (intro h; have := congrArg Fin.val h; simp at this; omega)

/-- Preorder `S1 ≼ S2` on `HalfPeriod n`: `S1.Nle k ≤ S2.Nle k` for all `2 * k + 2 < n`. -/
public def leNle {n : ℕ} (S1 S2 : HalfPeriod n) : Prop :=
  ∀ k, 2 * k + 2 < n → S1.Nle k ≤ S2.Nle k

/-- Sum of `Nle k` over all valid `k` (`2 * k + 2 < n`), used to extract `≼`-minimal elements. -/
private def score {n : ℕ} (S : HalfPeriod n) : ℕ :=
  ∑ k ∈ range ((n - 1) / 2), S.Nle k

/-- `S` is `≼`-minimal if no `HalfPeriod n` is strictly smaller in `leNle`. -/
public def IsMinimal {n : ℕ} (S : HalfPeriod n) : Prop :=
  ∀ S' : HalfPeriod n, leNle S' S → ∀ k, 2 * k + 2 < n → S'.Nle k = S.Nle k

public theorem exists_minimal_le {n : ℕ} (S0 : HalfPeriod n) :
    ∃ S : HalfPeriod n, leNle S S0 ∧ IsMinimal S := by
  classical
  have hex : ∃ m : ℕ, ∃ S : HalfPeriod n, leNle S S0 ∧ S.score = m :=
    ⟨S0.score, S0, fun _ _ => le_rfl, rfl⟩
  let m := Nat.find hex
  obtain ⟨S, hle, hscore⟩ := Nat.find_spec hex
  refine ⟨S, hle, fun S' hS' k hk => ?_⟩
  have hS'_S0 : leNle S' S0 := fun j hj => le_trans (hS' j hj) (hle j hj)
  have hm_le : m ≤ S'.score := Nat.find_min' hex ⟨S', hS'_S0, rfl⟩
  have hsc_le : S'.score ≤ S.score := Finset.sum_le_sum fun j hj =>
    hS' j (by rw [mem_range] at hj; omega)
  have hsc_eq : S'.score = S.score := by omega
  have hmem : k ∈ range ((n - 1) / 2) := by rw [mem_range]; omega
  by_contra hne
  have hlt : S'.Nle k < S.Nle k := lt_of_le_of_ne (hS' k hk) hne
  have hstrict : S'.score < S.score :=
    Finset.sum_lt_sum (fun j hj => hS' j (by rw [mem_range] at hj; omega)) ⟨k, hmem, hlt⟩
  omega

private theorem IsMinimal.rev {n : ℕ} {S : HalfPeriod n} (h : IsMinimal S) : IsMinimal S.rev := by
  intro S' hle k hk
  have hle' : leNle S'.rev S := fun j hj => by
    rw [S'.Nle_rev hj, ← S.Nle_rev hj]
    exact hle j hj
  have := h S'.rev hle' k hk
  rw [S'.Nle_rev hk] at this
  rw [S.Nle_rev hk]
  exact this

private theorem IsMinimal.shift {n : ℕ} {S : HalfPeriod n} (h : IsMinimal S) (hN : 0 < S.N) :
    IsMinimal (S.shift hN) := by
  intro S' hle k hk
  have hle' : leNle S' S := fun j hj => by
    rw [← S.Nle_shift hN hj]; exact hle j hj
  rw [S.Nle_shift hN hk]
  exact h S' hle' k hk

end LeapsInBounds.Proofs.RectilinearCrossingKEdge.HalfPeriod

namespace LeapsInBounds.Proofs.RectilinearCrossingKEdge.HalfPeriod

open RectilinearCrossing RectilinearCrossingKEdge Finset

/-- Cut index `u0 : Fin (M + 1)` for a strict order embedding `emb : Fin M ↪o Fin N` at threshold `ℓ`. -/
private def cutIndex {M N : ℕ} (emb : Fin M ↪o Fin N) (ℓ : ℕ) :
    { u0 : Fin (M + 1) // ∀ u : Fin M, u.val < u0.val ↔ (emb u).val < ℓ } := by
  let s : Finset (Fin M) := Finset.univ.filter (fun u => (emb u).val < ℓ)
  refine ⟨⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)⟩, fun u => ?_⟩
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    have hsub : s ⊆ Finset.univ.filter (fun v : Fin M => v.val < u.val) := by
      intro v hv
      simp only [s, mem_filter, mem_univ, true_and] at hv ⊢
      by_contra hvge; push Not at hvge
      have := emb.monotone (show u ≤ v from hvge)
      have : (emb u).val ≤ (emb v).val := this
      omega
    have hcard : (Finset.univ.filter (fun v : Fin M => v.val < u.val)).card = u.val := by
      have : (Finset.univ.filter (fun v : Fin M => v.val < u.val)).card = (range u.val).card := by
        refine Finset.card_bij (fun (v : Fin M) _ => v.val) ?_ ?_ ?_
        · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv; exact mem_range.mpr hv
        · intro v1 _ v2 _ h; exact Fin.ext h
        · intro i hi; rw [mem_range] at hi
          exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
      rw [this, Finset.card_range]
    have := Finset.card_le_card hsub
    have hlt' : u.val < s.card := hlt
    omega
  · intro hlt
    by_contra hge; push Not at hge
    have hsub : Finset.univ.filter (fun v : Fin M => v.val ≤ u.val) ⊆ s := by
      intro v hv
      simp only [s, mem_filter, mem_univ, true_and] at hv ⊢
      have := emb.monotone (show v ≤ u from hv)
      have : (emb v).val ≤ (emb u).val := this
      omega
    have hcard : (Finset.univ.filter (fun v : Fin M => v.val ≤ u.val)).card = u.val + 1 := by
      have : (Finset.univ.filter (fun v : Fin M => v.val ≤ u.val)).card = (range (u.val + 1)).card := by
        refine Finset.card_bij (fun (v : Fin M) _ => v.val) ?_ ?_ ?_
        · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv; rw [mem_range]; omega
        · intro v1 _ v2 _ h; exact Fin.ext h
        · intro i hi; rw [mem_range] at hi
          exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp; omega⟩, rfl⟩
      rw [this, Finset.card_range]
    have := Finset.card_le_card hsub
    have hge' : s.card ≤ u.val := hge
    omega

/-- Indicator for whether column `c` belongs to the `Nle k` band (`c ≤ k ∨ n - 2 - k ≤ c`). -/
private def inBand (n k c : ℕ) : Bool :=
  decide (c ≤ k ∨ n - 2 - k ≤ c)

private theorem Nle_eq_card_inBand {n : ℕ} (S : HalfPeriod n) {k : ℕ} (hk : 2 * k + 2 < n) :
    S.Nle k = (Finset.univ.filter (fun t : Fin S.N => inBand n k (S.col t) = true)).card := by
  unfold Nle ch
  have hsum : ∑ c ∈ range (k + 1),
      ((Finset.univ.filter (fun t : Fin S.N => S.col t = c)).card +
       (Finset.univ.filter (fun t : Fin S.N => S.col t = n - 2 - c)).card) =
      ∑ c ∈ range (k + 1),
        (Finset.univ.filter (fun t : Fin S.N => S.col t = c ∨ S.col t = n - 2 - c)).card := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hck : c ≤ k := by rw [mem_range] at hc; omega
    have hdisj : Disjoint (Finset.univ.filter (fun t : Fin S.N => S.col t = c))
        (Finset.univ.filter (fun t : Fin S.N => S.col t = n - 2 - c)) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [mem_filter] at h1 h2; omega
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext t; simp [mem_union, mem_filter]
  rw [hsum, ← Finset.card_biUnion]
  · congr 1; ext t
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and, inBand, decide_eq_true_eq]
    have hct := S.hcol t
    constructor
    · rintro ⟨c, hc, h1 | h2⟩ <;> omega
    · rintro (h1 | h2)
      · exact ⟨S.col t, by omega, Or.inl rfl⟩
      · exact ⟨n - 2 - S.col t, by omega, Or.inr (by omega)⟩
  · intro c1 hc1 c2 hc2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Finset.mem_coe, mem_range] at hc1 hc2
    simp only [mem_filter] at h1 h2
    omega

private theorem filter_inBand_list_eq_sum {n k : ℕ} (hk : 2 * k + 2 < n) (cs : List ℕ)
    (hbound : ∀ c ∈ cs, c + 1 < n) :
    (cs.filter (inBand n k)).length =
      ∑ c ∈ range (k + 1), (cs.count c + cs.count (n - 2 - c)) := by
  induction cs with
  | nil => simp
  | cons a l ih =>
    have ha : a + 1 < n := hbound a (by simp)
    have hl : ∀ c ∈ l, c + 1 < n := fun c hc => hbound c (by simp [hc])
    rw [List.filter_cons]
    have hsum : ∑ c ∈ range (k + 1), ((a :: l).count c + (a :: l).count (n - 2 - c)) =
        (∑ c ∈ range (k + 1), (l.count c + l.count (n - 2 - c))) +
        (∑ c ∈ range (k + 1), ((if a = c then 1 else 0) + (if a = n - 2 - c then 1 else 0))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [List.count_cons, beq_iff_eq]
      by_cases h1 : a = c <;> by_cases h2 : a = n - 2 - c <;> simp [h1, h2] <;> omega
    rw [hsum, ← ih hl]
    have hdelta : ∑ c ∈ range (k + 1), ((if a = c then 1 else 0) + (if a = n - 2 - c then 1 else 0)) =
        if inBand n k a = true then 1 else 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ c ∈ range (k + 1), (if a = c then 1 else 0) = if a ≤ k then 1 else 0 := by
        rw [Finset.sum_ite_eq]; simp [mem_range]
      have h2 : ∑ c ∈ range (k + 1), (if a = n - 2 - c then 1 else 0) =
          if n - 2 - k ≤ a then 1 else 0 := by
        by_cases hge : n - 2 - k ≤ a
        · simp only [hge, ↓reduceIte]
          have hmem : n - 2 - a ∈ range (k + 1) := by rw [mem_range]; omega
          rw [Finset.sum_eq_single (n - 2 - a)]
          · have ha_eq : n - 2 - (n - 2 - a) = a := by omega
            rw [ha_eq]; simp
          · intro c hc hne; rw [mem_range] at hc; split_ifs with heq <;> omega
          · intro hnot; exact (hnot hmem).elim
        · simp only [hge, ↓reduceIte]
          refine Finset.sum_eq_zero fun c hc => ?_
          rw [mem_range] at hc; split_ifs with heq <;> omega
      rw [h1, h2]
      unfold inBand
      by_cases hle : a ≤ k <;> by_cases hge : n - 2 - k ≤ a <;> simp [hle, hge]; omega
    rw [hdelta]
    cases hb : inBand n k a <;> simp [add_comm]

private theorem Nle_ofCols {n : ℕ} (cs : List ℕ) (hvalid : ValidCols (Equiv.refl (Fin n)) cs)
    (hend : ∀ i : Fin n, applyCols (Equiv.refl (Fin n)) cs i = Fin.rev i)
    {k : ℕ} (hk : 2 * k + 2 < n) :
    (ofCols cs hvalid hend).Nle k = (cs.filter (inBand n k)).length := by
  have hbound : ∀ c ∈ cs, c + 1 < n := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact (validCols_take_step _ cs hvalid ⟨i, hi⟩).1
  rw [filter_inBand_list_eq_sum hk cs hbound]
  unfold Nle
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ch_ofCols, ch_ofCols]

private theorem filter_sliceCols {n : ℕ} (S : HalfPeriod n) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ S.N) (P : ℕ → Bool) :
    ((sliceCols S a b hb).filter P).length =
      (Finset.univ.filter (fun t : Fin S.N => a ≤ t.val ∧ t.val < b ∧ P (S.col t) = true)).card := by
  unfold sliceCols
  let s : List ℕ := (List.range' a (b - a)).filter (fun i =>
    if h : i < S.N then P (S.col ⟨i, h⟩) else false)
  have hlen_eq : (((List.range' a (b - a)).attach.map fun ⟨i, hi⟩ =>
      S.col ⟨i, by rw [List.mem_range'] at hi; omega⟩).filter P).length = s.length := by
    dsimp only [s]
    suffices ∀ (l : List ℕ) (hl : ∀ i ∈ l, i < S.N),
        ((l.attach.map fun ⟨i, hi⟩ => S.col ⟨i, hl i hi⟩).filter P).length =
        (l.filter (fun i => if h : i < S.N then P (S.col ⟨i, h⟩) else false)).length by
      exact this (List.range' a (b - a)) (fun i hi => by rw [List.mem_range'] at hi; omega)
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx : x < S.N := hl x (by simp)
      have hxs : ∀ i ∈ xs, i < S.N := fun i hi => hl i (by simp [hi])
      simp only [List.attach_cons, List.map_cons, List.filter_cons, hx, ↓reduceDIte]
      have hmap : List.map (fun y : { y // y ∈ x :: xs } => S.col ⟨y.val, hl y.val y.property⟩)
          (List.map (fun y : { y // y ∈ xs } => ⟨y.val, List.mem_cons_of_mem _ y.property⟩) xs.attach) =
          List.map (fun y : { y // y ∈ xs } => S.col ⟨y.val, hxs y.val y.property⟩) xs.attach := by
        rw [List.map_map]; rfl
      rw [hmap]
      cases hPx : P (S.col ⟨x, hx⟩) <;> simp [ih hxs]
  rw [hlen_eq]
  have hnodup : s.Nodup := (List.nodup_range' (s := a) (n := b - a) (step := 1) (by decide)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun i hi => (⟨i, by
      rw [List.mem_toFinset] at hi
      simp only [s, List.mem_filter, List.mem_range'] at hi
      obtain ⟨⟨k, hk, hki⟩, _⟩ := hi
      omega⟩ : Fin S.N)) ?_ ?_ ?_
  · intro i hi
    rw [List.mem_toFinset] at hi
    simp only [s, List.mem_filter, List.mem_range'] at hi
    obtain ⟨⟨k, hk, hki⟩, hP⟩ := hi
    have hiN : i < S.N := by omega
    simp only [hiN, ↓reduceDIte] at hP
    exact mem_filter.mpr ⟨mem_univ _, by simp; omega, by simp; omega, hP⟩
  · intro i1 _ i2 _ heq
    exact congrArg Fin.val heq
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    refine ⟨t.val, ?_, Fin.ext rfl⟩
    rw [List.mem_toFinset]
    simp only [s, List.mem_filter, List.mem_range', t.isLt, ↓reduceDIte]
    exact ⟨⟨t.val - a, by omega, by omega⟩, ht.2.2⟩

/-- In any `HalfPeriod (m + 1)`, element `0` can never sit on the right of a swap. -/
private theorem perm_right_ne_zero {m : ℕ} (S : HalfPeriod (m + 1)) (t : Fin S.N) :
    S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ ≠ 0 := by
  intro h
  have hlt := (S.hstep t).1
  rw [h] at hlt
  exact Nat.not_lt_zero _ hlt

/-- Position of `0` increases by 1 when it swaps and stays unchanged otherwise. -/
private theorem pos_zero_step {m : ℕ} (S : HalfPeriod (m + 1)) (t : Fin S.N) :
    (S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ = 0 →
      (S.pos t.castSucc 0).val = S.col t ∧ (S.pos t.succ 0).val = S.col t + 1) ∧
    (S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ ≠ 0 →
      S.pos t.succ 0 = S.pos t.castSucc 0) := by
  let c : Fin (m + 1) := ⟨S.col t, by have := S.hcol t; omega⟩
  let c1 : Fin (m + 1) := ⟨S.col t + 1, S.hcol t⟩
  constructor
  · intro h0
    have hp : S.pos t.castSucc 0 = c := by unfold pos; rw [Equiv.symm_apply_eq]; exact h0.symm
    have hp' : S.pos t.succ 0 = c1 := by rw [S.pos_step t, hp, Equiv.swap_apply_left]
    exact ⟨congrArg Fin.val hp, congrArg Fin.val hp'⟩
  · intro hne
    have hp1 : S.pos t.castSucc 0 ≠ c := fun h => hne (by change S.perm t.castSucc c = 0; rw [← h, pos, Equiv.apply_symm_apply])
    have hp2 : S.pos t.castSucc 0 ≠ c1 := fun h =>
      S.perm_right_ne_zero t (by change S.perm t.castSucc c1 = 0; rw [← h, pos, Equiv.apply_symm_apply])
    rw [S.pos_step t, Equiv.swap_apply_of_ne_of_ne hp1 hp2]

private theorem pos_zero_mono {m : ℕ} (S : HalfPeriod (m + 1)) {s t : Fin (S.N + 1)} (hst : s ≤ t) :
    (S.pos s 0).val ≤ (S.pos t 0).val := by
  suffices ∀ d : ℕ, ∀ s : Fin (S.N + 1), (hd : s.val + d ≤ S.N) →
      (S.pos s 0).val ≤ (S.pos ⟨s.val + d, by omega⟩ 0).val by
    have := this (t.val - s.val) s (by omega)
    have heq : (⟨s.val + (t.val - s.val), by omega⟩ : Fin (S.N + 1)) = t := by ext; simp; omega
    rwa [heq] at this
  intro d
  induction d with
  | zero => intro s _; simp
  | succ d ih =>
    intro s hd
    have hprev := ih s (by omega)
    let u : Fin S.N := ⟨s.val + d, by omega⟩
    have hcast : u.castSucc = ⟨s.val + d, by omega⟩ := rfl
    have hsucc : u.succ = ⟨s.val + (d + 1), by omega⟩ := by ext; simp [u]; omega
    rw [← hsucc]
    by_cases h0 : S.perm u.castSucc ⟨S.col u, by have := S.hcol u; omega⟩ = 0
    · obtain ⟨h1, h2⟩ := (S.pos_zero_step u).1 h0
      rw [hcast] at h1; omega
    · have h2 := (S.pos_zero_step u).2 h0
      rw [h2, hcast]; exact hprev

/-- In any `HalfPeriod (m + 1)`, element `Fin.last m` can never sit on the left of a swap. -/
private theorem perm_left_ne_last {m : ℕ} (S : HalfPeriod (m + 1)) (t : Fin S.N) :
    S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ ≠ Fin.last m := by
  intro h
  have hlt := (S.hstep t).1
  rw [h] at hlt
  exact not_lt_of_ge (Fin.le_last _) hlt

/-- Position of `Fin.last m` decreases by 1 when it swaps and stays unchanged otherwise. -/
private theorem pos_last_step {m : ℕ} (S : HalfPeriod (m + 1)) (t : Fin S.N) :
    (S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last m →
      (S.pos t.castSucc (Fin.last m)).val = S.col t + 1 ∧
      (S.pos t.succ (Fin.last m)).val = S.col t) ∧
    (S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ ≠ Fin.last m →
      S.pos t.succ (Fin.last m) = S.pos t.castSucc (Fin.last m)) := by
  let c : Fin (m + 1) := ⟨S.col t, by have := S.hcol t; omega⟩
  let c1 : Fin (m + 1) := ⟨S.col t + 1, S.hcol t⟩
  constructor
  · intro hL
    have hp : S.pos t.castSucc (Fin.last m) = c1 := by
      unfold pos; rw [Equiv.symm_apply_eq]; exact hL.symm
    have hp' : S.pos t.succ (Fin.last m) = c := by rw [S.pos_step t, hp, Equiv.swap_apply_right]
    exact ⟨congrArg Fin.val hp, congrArg Fin.val hp'⟩
  · intro hne
    have hp1 : S.pos t.castSucc (Fin.last m) ≠ c := fun h =>
      S.perm_left_ne_last t (by change S.perm t.castSucc c = Fin.last m; rw [← h, pos, Equiv.apply_symm_apply])
    have hp2 : S.pos t.castSucc (Fin.last m) ≠ c1 := fun h =>
      hne (by change S.perm t.castSucc c1 = Fin.last m; rw [← h, pos, Equiv.apply_symm_apply])
    rw [S.pos_step t, Equiv.swap_apply_of_ne_of_ne hp1 hp2]

private theorem pos_last_anti {m : ℕ} (S : HalfPeriod (m + 1)) {s t : Fin (S.N + 1)} (hst : s ≤ t) :
    (S.pos t (Fin.last m)).val ≤ (S.pos s (Fin.last m)).val := by
  suffices ∀ d : ℕ, ∀ s : Fin (S.N + 1), (hd : s.val + d ≤ S.N) →
      (S.pos ⟨s.val + d, by omega⟩ (Fin.last m)).val ≤ (S.pos s (Fin.last m)).val by
    have := this (t.val - s.val) s (by omega)
    have heq : (⟨s.val + (t.val - s.val), by omega⟩ : Fin (S.N + 1)) = t := by ext; simp; omega
    rwa [heq] at this
  intro d
  induction d with
  | zero => intro s _; simp
  | succ d ih =>
    intro s hd
    have hprev := ih s (by omega)
    let u : Fin S.N := ⟨s.val + d, by omega⟩
    have hcast : u.castSucc = ⟨s.val + d, by omega⟩ := rfl
    have hsucc : u.succ = ⟨s.val + (d + 1), by omega⟩ := by ext; simp [u]; omega
    rw [← hsucc]
    by_cases hL : S.perm u.castSucc ⟨S.col u + 1, S.hcol u⟩ = Fin.last m
    · obtain ⟨h1, h2⟩ := (S.pos_last_step u).1 hL
      rw [hcast] at h1; omega
    · have h2 := (S.pos_last_step u).2 hL
      rw [h2, hcast]; exact hprev

/-- Swaps involving `0` on `[a, b)` hit each column in `[pos a 0, pos b 0)` exactly once. -/
private theorem zero_swaps_filter_eq_range' {m : ℕ} (S : HalfPeriod (m + 1))
    {a b : Fin (S.N + 1)} (hab : a ≤ b) (P : ℕ → Bool) :
    (Finset.univ.filter (fun t : Fin S.N =>
      a.val ≤ t.val ∧ t.val < b.val ∧
      S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ = 0 ∧
      P (S.col t) = true)).card =
    ((List.range' (S.pos a 0).val ((S.pos b 0).val - (S.pos a 0).val)).filter P).length := by
  have hnodup : ((List.range' (S.pos a 0).val ((S.pos b 0).val - (S.pos a 0).val)).filter P).Nodup :=
    (List.nodup_range' (s := (S.pos a 0).val) (n := (S.pos b 0).val - (S.pos a 0).val) (step := 1) (by decide)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun t _ => S.col t) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    obtain ⟨h1, h2, h0, hP⟩ := ht
    obtain ⟨hc1, hc2⟩ := (S.pos_zero_step t).1 h0
    have hle1 : (S.pos a 0).val ≤ (S.pos t.castSucc 0).val := S.pos_zero_mono h1
    have hle2 : (S.pos t.succ 0).val ≤ (S.pos b 0).val := S.pos_zero_mono h2
    rw [List.mem_toFinset, List.mem_filter, List.mem_range']
    exact ⟨⟨S.col t - (S.pos a 0).val, by omega, by omega⟩, hP⟩
  · intro t1 ht1 t2 ht2 heq
    simp only [mem_filter, mem_univ, true_and] at ht1 ht2
    obtain ⟨hc1, hc1'⟩ := (S.pos_zero_step t1).1 ht1.2.2.1
    obtain ⟨hc2, hc2'⟩ := (S.pos_zero_step t2).1 ht2.2.2.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : t1.succ ≤ t2.castSucc := hlt
      have := S.pos_zero_mono hle
      omega
    · have hle : t2.succ ≤ t1.castSucc := hgt
      have := S.pos_zero_mono hle
      omega
  · intro c hc
    rw [List.mem_toFinset, List.mem_filter, List.mem_range'] at hc
    obtain ⟨⟨j, hj, hjc⟩, hP⟩ := hc
    have hstep_up : ∀ u : Fin S.N, (S.pos u.succ 0).val ≤ (S.pos u.castSucc 0).val + 1 := by
      intro u
      by_cases h0 : S.perm u.castSucc ⟨S.col u, by have := S.hcol u; omega⟩ = 0
      · obtain ⟨h1, h2⟩ := (S.pos_zero_step u).1 h0; omega
      · have h2 := (S.pos_zero_step u).2 h0; rw [h2]; omega
    have ha_le : (S.pos ⟨a.val, by omega⟩ 0).val ≤ c := by
      have : (⟨a.val, by omega⟩ : Fin (S.N + 1)) = a := Fin.ext rfl
      rw [this]; omega
    have hb_gt : c < (S.pos ⟨b.val, by omega⟩ 0).val := by
      have : (⟨b.val, by omega⟩ : Fin (S.N + 1)) = b := Fin.ext rfl
      rw [this]; omega
    obtain ⟨t, ht1, ht2, htc1, htc2⟩ :=
      first_crossing_up_ivl (fun i => (S.pos i 0).val) hstep_up hab (by omega) ha_le hb_gt
    have h0 : S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ = 0 := by
      by_contra hne
      have := (S.pos_zero_step t).2 hne
      rw [this] at htc2; omega
    obtain ⟨hcol, _⟩ := (S.pos_zero_step t).1 h0
    have hcol_eq : S.col t = c := by omega
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht1, ht2, h0, by rwa [hcol_eq]⟩, hcol_eq⟩

/-- Swaps involving `Fin.last m` on `[a, b)` hit each column in `[pos b (last m), pos a (last m))` exactly once. -/
private theorem last_swaps_filter_eq_range' {m : ℕ} (S : HalfPeriod (m + 1))
    {a b : Fin (S.N + 1)} (hab : a ≤ b) (P : ℕ → Bool) :
    (Finset.univ.filter (fun t : Fin S.N =>
      a.val ≤ t.val ∧ t.val < b.val ∧
      S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last m ∧
      P (S.col t) = true)).card =
    ((List.range' (S.pos b (Fin.last m)).val
      ((S.pos a (Fin.last m)).val - (S.pos b (Fin.last m)).val)).filter P).length := by
  have hnodup : ((List.range' (S.pos b (Fin.last m)).val
      ((S.pos a (Fin.last m)).val - (S.pos b (Fin.last m)).val)).filter P).Nodup :=
    (List.nodup_range' (s := (S.pos b (Fin.last m)).val)
      (n := (S.pos a (Fin.last m)).val - (S.pos b (Fin.last m)).val) (step := 1) (by decide)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun t _ => S.col t) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    obtain ⟨h1, h2, hL, hP⟩ := ht
    obtain ⟨hc1, hc2⟩ := (S.pos_last_step t).1 hL
    have hle1 : (S.pos t.castSucc (Fin.last m)).val ≤ (S.pos a (Fin.last m)).val := S.pos_last_anti h1
    have hle2 : (S.pos b (Fin.last m)).val ≤ (S.pos t.succ (Fin.last m)).val := S.pos_last_anti h2
    rw [List.mem_toFinset, List.mem_filter, List.mem_range']
    exact ⟨⟨S.col t - (S.pos b (Fin.last m)).val, by omega, by omega⟩, hP⟩
  · intro t1 ht1 t2 ht2 heq
    simp only [mem_filter, mem_univ, true_and] at ht1 ht2
    obtain ⟨hc1, hc1'⟩ := (S.pos_last_step t1).1 ht1.2.2.1
    obtain ⟨hc2, hc2'⟩ := (S.pos_last_step t2).1 ht2.2.2.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : t1.succ ≤ t2.castSucc := hlt
      have := S.pos_last_anti hle
      omega
    · have hle : t2.succ ≤ t1.castSucc := hgt
      have := S.pos_last_anti hle
      omega
  · intro c hc
    rw [List.mem_toFinset, List.mem_filter, List.mem_range'] at hc
    obtain ⟨⟨j, hj, hjc⟩, hP⟩ := hc
    have hstep_down : ∀ u : Fin S.N,
        (S.pos u.castSucc (Fin.last m)).val ≤ (S.pos u.succ (Fin.last m)).val + 1 := by
      intro u
      by_cases hL : S.perm u.castSucc ⟨S.col u + 1, S.hcol u⟩ = Fin.last m
      · obtain ⟨h1, h2⟩ := (S.pos_last_step u).1 hL; omega
      · have h2 := (S.pos_last_step u).2 hL; rw [h2]; omega
    have ha_gt : c < (S.pos ⟨a.val, by omega⟩ (Fin.last m)).val := by
      have : (⟨a.val, by omega⟩ : Fin (S.N + 1)) = a := Fin.ext rfl
      rw [this]; omega
    have hb_le : (S.pos ⟨b.val, by omega⟩ (Fin.last m)).val ≤ c := by
      have : (⟨b.val, by omega⟩ : Fin (S.N + 1)) = b := Fin.ext rfl
      rw [this]; omega
    obtain ⟨t, ht1, ht2, htc1, htc2⟩ :=
      first_crossing_down_ivl (fun i => (S.pos i (Fin.last m)).val) hstep_down hab (by omega) ha_gt hb_le
    have hL : S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last m := by
      by_contra hne
      have := (S.pos_last_step t).2 hne
      rw [this] at htc2; omega
    obtain ⟨hcol, _⟩ := (S.pos_last_step t).1 hL
    have hcol_eq : S.col t = c := by omega
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht1, ht2, hL, by rwa [hcol_eq]⟩, hcol_eq⟩

/-- Operation 2 consequence: in any `≼`-minimal `S : HalfPeriod (m + 1)`, once `0` reaches `m / 2`
at time `ℓ`, no swap at `t ≥ ℓ` not involving `0` can occur to the right of `0`. -/
private theorem no_right_swap_after_half {m : ℕ} (S : HalfPeriod (m + 1)) (hmin : IsMinimal S)
    (ℓ : Fin (S.N + 1)) (hL : m / 2 ≤ (S.pos ℓ 0).val) :
    ∀ t : Fin S.N, ℓ.val ≤ t.val →
      S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ ≠ 0 →
      S.col t + 1 < (S.pos t.castSucc 0).val := by
  classical
  obtain ⟨S0, emb, hrange, hcol_eq, hdichot, hperm_cut⟩ := S.deleteElem 0
  obtain ⟨u0, hcut⟩ := cutIndex emb ℓ.val
  let p0 : Fin (m + 1) := S.pos ℓ 0
  let cs1 : List ℕ := sliceCols S 0 ℓ.val (by omega)
  let cs_sw : List ℕ := List.range' p0.val (m - p0.val)
  let cs2 : List ℕ := sliceCols S0 u0.val S0.N (by omega)
  let cs : List ℕ := cs1 ++ cs_sw ++ cs2
  have h1 := sliceCols_valid_and_apply S (Nat.zero_le ℓ.val) (by omega)
  have hstart : S.perm ⟨0, by omega⟩ = Equiv.refl (Fin (m + 1)) := S.hstart
  have hℓ : (⟨ℓ.val, by omega⟩ : Fin (S.N + 1)) = ℓ := Fin.ext rfl
  rw [hstart, hℓ] at h1
  have hp0 : S.perm ℓ p0 = 0 := by simp [p0, pos]
  have hsw := sweepRight_zero (S.perm ℓ) p0 hp0
  have h2 := sliceCols_valid_and_apply S0 (by omega : u0.val ≤ S0.N) le_rfl
  have hu0_eq : (⟨u0.val, by omega⟩ : Fin (S0.N + 1)) = u0 := Fin.ext rfl
  rw [hu0_eq, hperm_cut ℓ u0 hcut] at h2
  have h2_lift := validCols_and_applyCols_liftAtLast 0 (delElemPerm 0 (S.perm ℓ)) cs2 h2.1
  have hvalid : ValidCols (Equiv.refl (Fin (m + 1))) cs := by
    dsimp only [cs]
    rw [validCols_append, validCols_append]
    refine ⟨⟨h1.1, ?_⟩, ?_⟩
    · rw [h1.2]; exact hsw.1
    · rw [applyCols_append _ _ _ h1.1, h1.2, hsw.2]
      exact h2_lift.1
  have hend : ∀ i : Fin (m + 1), applyCols (Equiv.refl (Fin (m + 1))) cs i = Fin.rev i := by
    intro i
    dsimp only [cs]
    rw [applyCols_append _ _ _ (by rw [validCols_append]; exact ⟨h1.1, by rw [h1.2]; exact hsw.1⟩)]
    rw [applyCols_append _ _ _ h1.1, h1.2, hsw.2, h2_lift.2, h2.2]
    have hS0_end : S0.perm ⟨S0.N, by omega⟩ = Fin.revPerm := by
      apply Equiv.ext; intro j; exact S0.hend j
    rw [hS0_end]
    exact liftAtLast_rev_zero i
  let S' : HalfPeriod (m + 1) := ofCols cs hvalid hend
  -- Helper: compare inBand for S0.col u vs S.col (emb u) when u ≥ u0
  have hinBand_le : ∀ k : ℕ, 2 * k + 2 < m + 1 → ∀ u : Fin S0.N, u0.val ≤ u.val →
      inBand (m + 1) k (S0.col u) = true → inBand (m + 1) k (S.col (emb u)) = true := by
    intro k hk u hu hB
    have hℓ_le : ℓ ≤ (emb u).castSucc := by
      change ℓ.val ≤ (emb u).val
      by_contra hlt; push Not at hlt
      have := (hcut u).mpr hlt; omega
    have hpos_ge : m / 2 ≤ (S.pos (emb u).castSucc 0).val :=
      le_trans hL (S.pos_zero_mono hℓ_le)
    rw [hcol_eq u] at hB
    simp only [inBand, decide_eq_true_eq] at hB ⊢
    split_ifs at hB with hlt
    · exact hB
    · rcases hdichot u with h1' | h2'
      · exact (hlt h1').elim
      · omega
  -- Split S's inBand swaps into 3 disjoint parts matching cs1, cs_sw, cs2
  have hsplit_S : ∀ k : ℕ, 2 * k + 2 < m + 1 →
      S.Nle k =
        (Finset.univ.filter (fun t : Fin S.N => 0 ≤ t.val ∧ t.val < ℓ.val ∧
          inBand (m + 1) k (S.col t) = true)).card +
        ((List.range' p0.val (m - p0.val)).filter (inBand (m + 1) k)).length +
        (Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
          inBand (m + 1) k (S.col (emb u)) = true)).card := by
    intro k hk
    rw [S.Nle_eq_card_inBand hk]
    let A := Finset.univ.filter (fun t : Fin S.N => t.val < ℓ.val ∧ inBand (m + 1) k (S.col t) = true)
    let B := Finset.univ.filter (fun t : Fin S.N => ℓ.val ≤ t.val ∧
      S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ = 0 ∧
      inBand (m + 1) k (S.col t) = true)
    let C := Finset.univ.filter (fun t : Fin S.N => ℓ.val ≤ t.val ∧
      S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ ≠ 0 ∧
      inBand (m + 1) k (S.col t) = true)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [A, B, mem_filter] at h1 h2; omega
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [A, B, C, mem_union, mem_filter] at h1 h2
      rcases h1 with h1 | h1
      · omega
      · exact h2.2.2.1 h1.2.2.1
    have hunion : A ∪ B ∪ C = Finset.univ.filter (fun t : Fin S.N => inBand (m + 1) k (S.col t) = true) := by
      ext t; simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and]
      by_cases hlt : t.val < ℓ.val
      · have hnot : ¬ (ℓ.val ≤ t.val) := by omega
        simp [hlt, hnot]
      · have hle : ℓ.val ≤ t.val := by omega
        by_cases h0 : S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ = 0 <;> simp [hlt, hle, h0]
    rw [← hunion, card_union_of_disjoint hABC, card_union_of_disjoint hAB]
    have hA : A.card = (Finset.univ.filter (fun t : Fin S.N => 0 ≤ t.val ∧ t.val < ℓ.val ∧
        inBand (m + 1) k (S.col t) = true)).card := by
      congr 1
    have hB : B.card = ((List.range' p0.val (m - p0.val)).filter (inBand (m + 1) k)).length := by
      have hz := S.zero_swaps_filter_eq_range' (a := ℓ) (b := ⟨S.N, by omega⟩) (by change ℓ.val ≤ S.N; omega) (inBand (m + 1) k)
      have hposN : (S.pos ⟨S.N, by omega⟩ 0).val = m := by
        rw [S.pos_end]; simp [Fin.rev]
      rw [hposN] at hz
      rw [← hz]
      congr 1; ext t; simp [B]
    have hC : C.card = (Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
        inBand (m + 1) k (S.col (emb u)) = true)).card := by
      symm
      refine Finset.card_bij (fun u _ => emb u) ?_ ?_ ?_
      · intro u hu
        simp only [C, mem_filter, mem_univ, true_and] at hu ⊢
        have hmem : emb u ∈ Set.range emb := ⟨u, rfl⟩
        have hne := ((hrange (emb u)).mp hmem).1
        have hge : ℓ.val ≤ (emb u).val := by
          by_contra hlt; push Not at hlt; have := (hcut u).mpr hlt; omega
        exact ⟨hge, hne, hu.2.2⟩
      · intro u1 _ u2 _ heq; exact emb.injective heq
      · intro t ht
        simp only [C, mem_filter, mem_univ, true_and] at ht
        have hmem : t ∈ Set.range emb := (hrange t).mpr ⟨ht.2.1, S.perm_right_ne_zero t⟩
        obtain ⟨u, rfl⟩ := hmem
        have hu_ge : u0.val ≤ u.val := by
          by_contra hlt; push Not at hlt; have := (hcut u).mp hlt; omega
        exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu_ge, u.isLt, ht.2.2⟩, rfl⟩
    rw [hA, hB, hC]
  have hS'_eq : ∀ k : ℕ, 2 * k + 2 < m + 1 →
      S'.Nle k =
        (Finset.univ.filter (fun t : Fin S.N => 0 ≤ t.val ∧ t.val < ℓ.val ∧
          inBand (m + 1) k (S.col t) = true)).card +
        ((List.range' p0.val (m - p0.val)).filter (inBand (m + 1) k)).length +
        (Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
          inBand (m + 1) k (S0.col u) = true)).card := by
    intro k hk
    rw [Nle_ofCols cs hvalid hend hk]
    dsimp only [cs]
    rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
    rw [filter_sliceCols S (Nat.zero_le ℓ.val) (by omega) (inBand (m + 1) k)]
    rw [filter_sliceCols S0 (by omega : u0.val ≤ S0.N) le_rfl (inBand (m + 1) k)]
  have hle_all : leNle S' S := by
    intro k hk
    rw [hS'_eq k hk, hsplit_S k hk]
    have hsub : Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
          inBand (m + 1) k (S0.col u) = true) ⊆
        Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
          inBand (m + 1) k (S.col (emb u)) = true) := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨hu.1, hu.2.1, hinBand_le k hk u hu.1 hu.2.2⟩
    have := Finset.card_le_card hsub
    omega
  -- Now prove the claim by contradiction
  intro t ht hne0
  have hmem : t ∈ Set.range emb := (hrange t).mpr ⟨hne0, S.perm_right_ne_zero t⟩
  obtain ⟨u, rfl⟩ := hmem
  rcases hdichot u with hleft | hright
  · exact hleft
  · exfalso
    have hu_ge : u0.val ≤ u.val := by
      by_contra hlt; push Not at hlt; have := (hcut u).mp hlt; omega
    have hpos_ge : m / 2 ≤ (S.pos (emb u).castSucc 0).val :=
      le_trans hL (S.pos_zero_mono ht)
    have hct := S.hcol (emb u)
    let k := m - 1 - S.col (emb u)
    have hk : 2 * k + 2 < m + 1 := by omega
    have hS'_eq_S := hmin S' hle_all k hk
    rw [hS'_eq k hk, hsplit_S k hk] at hS'_eq_S
    have hsub : Finset.univ.filter (fun v : Fin S0.N => u0.val ≤ v.val ∧ v.val < S0.N ∧
          inBand (m + 1) k (S0.col v) = true) ⊂
        Finset.univ.filter (fun v : Fin S0.N => u0.val ≤ v.val ∧ v.val < S0.N ∧
          inBand (m + 1) k (S.col (emb v)) = true) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv => by
          simp only [mem_filter, mem_univ, true_and] at hv ⊢
          exact ⟨hv.1, hv.2.1, hinBand_le k hk v hv.1 hv.2.2⟩, fun heq => ?_⟩
      have hu_in : u ∈ Finset.univ.filter (fun v : Fin S0.N => u0.val ≤ v.val ∧ v.val < S0.N ∧
          inBand (m + 1) k (S.col (emb v)) = true) := by
        simp only [mem_filter, mem_univ, true_and, inBand, decide_eq_true_eq]
        exact ⟨hu_ge, u.isLt, Or.inr (by omega)⟩
      rw [← heq] at hu_in
      simp only [mem_filter, mem_univ, true_and, hcol_eq u, inBand, decide_eq_true_eq] at hu_in
      have hnot : ¬ (S.col (emb u) + 1 < (S.pos (emb u).castSucc 0).val) := by omega
      simp only [hnot, ↓reduceIte] at hu_in
      omega
    have := Finset.card_lt_card hsub
    omega

/-- Operation 3 consequence: in any `≼`-minimal `S : HalfPeriod (m + 1)` (`3 ≤ m`),
if at time `ℓ` we have `m / 2 ≤ pos ℓ 0 < pos ℓ (Fin.last m)`, then `pos ℓ (Fin.last m) = m`. -/
private theorem last_at_end_at_half {m : ℕ} (hm : 3 ≤ m) (S : HalfPeriod (m + 1)) (hmin : IsMinimal S)
    (ℓ : Fin (S.N + 1))
    (hL : m / 2 ≤ (S.pos ℓ 0).val)
    (hLR : (S.pos ℓ 0).val < (S.pos ℓ (Fin.last m)).val) :
    (S.pos ℓ (Fin.last m)).val = m := by
  classical
  by_contra hne_m
  let L := (S.pos ℓ 0).val
  let R := (S.pos ℓ (Fin.last m)).val
  have hR_lt : R < m := by have := (S.pos ℓ (Fin.last m)).isLt; omega
  obtain ⟨S0, emb0, hrange0, hcol0, hdichot0, hperm0⟩ := S.deleteElem 0
  obtain ⟨SL, embL, hrangeL, hcolL, hdichotL, hpermL⟩ := S.deleteElem (Fin.last m)
  obtain ⟨u0, hcut0⟩ := cutIndex emb0 ℓ.val
  obtain ⟨v0, hcutL⟩ := cutIndex embL ℓ.val
  let cs1 : List ℕ := sliceCols SL 0 v0.val (by omega)
  let cs_sw0 : List ℕ := List.range' L (m - L)
  let cs_swL : List ℕ := (List.range' (R - 1) (m - R)).reverse
  let cs2 : List ℕ := sliceCols S0 u0.val S0.N (by omega)
  let cs : List ℕ := cs1 ++ cs_sw0 ++ cs_swL ++ cs2
  -- Validity and endpoint of each piece
  have h1 := sliceCols_valid_and_apply SL (Nat.zero_le v0.val) (by omega)
  have hSL_start : SL.perm ⟨0, by omega⟩ = Equiv.refl (Fin m) := SL.hstart
  have hv0_eq : (⟨v0.val, by omega⟩ : Fin (SL.N + 1)) = v0 := Fin.ext rfl
  rw [hSL_start, hv0_eq, hpermL ℓ v0 hcutL] at h1
  have h1_lift := validCols_and_applyCols_liftAtLast (Fin.last m) (Equiv.refl (Fin m)) cs1 h1.1
  rw [liftAtLast_refl_last, h1.2] at h1_lift
  let π1 : Equiv.Perm (Fin (m + 1)) := liftAtLast (Fin.last m) (delElemPerm (Fin.last m) (S.perm ℓ))
  have hπ1_L : π1 ⟨L, by omega⟩ = 0 := by
    have hL_cast : (⟨L, by omega⟩ : Fin (m + 1)) = (⟨L, by omega⟩ : Fin m).castSucc := rfl
    rw [hL_cast, liftAtLast_castSucc, delElemPerm_apply, Fin.succAbove_last]
    have hsymm : (S.perm ℓ).symm (Fin.last m) = S.pos ℓ (Fin.last m) := rfl
    have hsucc : (S.pos ℓ (Fin.last m)).succAbove ⟨L, by omega⟩ = S.pos ℓ 0 := by
      rw [Fin.succAbove_of_castSucc_lt]
      · ext; rfl
      · change L < R; exact hLR
    have hval : (S.perm ℓ) (((S.perm ℓ).symm (Fin.last m)).succAbove ⟨L, by omega⟩) = 0 := by
      rw [hsymm, hsucc, pos, Equiv.apply_symm_apply]
    have hps : predSkip (Fin.last m) ((S.perm ℓ) (((S.perm ℓ).symm (Fin.last m)).succAbove ⟨L, by omega⟩))
        (perm_succAbove_ne (Fin.last m) (S.perm ℓ) ⟨L, by omega⟩) =
        predSkip (Fin.last m) 0 (by intro h; have := congrArg Fin.val h; simp at this; omega) :=
      predSkip_congr hval
    rw [hps]; ext; simp only [predSkip]; split_ifs <;> rfl
  have hsw0 := sweepRight_zero π1 ⟨L, by omega⟩ hπ1_L
  let π2 : Equiv.Perm (Fin (m + 1)) := liftAtLast 0 (delElemPerm 0 π1)
  have hπ2_m1 : π2 ⟨m - 1, by omega⟩ = Fin.last m := by
    have hm1_cast : (⟨m - 1, by omega⟩ : Fin (m + 1)) = (⟨m - 1, by omega⟩ : Fin m).castSucc := rfl
    rw [hm1_cast, liftAtLast_castSucc, delElemPerm_apply, succAbove_predSkip]
    have hsymm : π1.symm 0 = ⟨L, by omega⟩ := by rw [Equiv.symm_apply_eq]; exact hπ1_L.symm
    have hsucc : (⟨L, by omega⟩ : Fin (m + 1)).succAbove ⟨m - 1, by omega⟩ = Fin.last m := by
      rw [Fin.succAbove_of_le_castSucc]
      · ext; simp; omega
      · change L ≤ m - 1; omega
    rw [hsymm, hsucc, liftAtLast_last]
  have hswL := sweepLeft_last π2 (a := R - 1) (b := m - 1) (by omega) (by omega) hπ2_m1
  have hsub_eq : m - 1 - (R - 1) = m - R := by omega
  rw [hsub_eq] at hswL
  -- Show applyCols π2 cs_swL = liftAtLast 0 (delElemPerm 0 (S.perm ℓ))
  have hπ3_eq : applyCols π2 cs_swL = liftAtLast 0 (delElemPerm 0 (S.perm ℓ)) := by
    have hπ1_val : ∀ j : Fin m, π1 j.castSucc = S.perm ℓ ((S.pos ℓ (Fin.last m)).succAbove j) := by
      intro j
      rw [liftAtLast_castSucc, delElemPerm_apply, succAbove_predSkip]
      rfl
    have hπ2_val : ∀ j : Fin m, π2 j.castSucc = π1 ((⟨L, by omega⟩ : Fin (m + 1)).succAbove j) := by
      intro j
      rw [liftAtLast_castSucc, delElemPerm_apply, succAbove_predSkip]
      have hsymm : π1.symm 0 = ⟨L, by omega⟩ := by rw [Equiv.symm_apply_eq]; exact hπ1_L.symm
      rw [hsymm]
    have hRHS_val : ∀ j : Fin m,
        liftAtLast 0 (delElemPerm 0 (S.perm ℓ)) j.castSucc = S.perm ℓ ((S.pos ℓ 0).succAbove j) := by
      intro j
      rw [liftAtLast_castSucc, delElemPerm_apply, succAbove_predSkip]
      rfl
    apply Equiv.ext; intro i
    rw [hswL.2 i]
    refine Fin.lastCases ?_ ?_ i
    · have h1' : ¬ (m < R - 1) := by omega
      have h2' : ¬ (m = R - 1) := by omega
      have h3' : ¬ (m ≤ m - 1) := by omega
      simp only [Fin.val_last, h1', h2', h3', ↓reduceIte, liftAtLast_last]
      exact liftAtLast_last 0 _
    · intro j
      rw [hRHS_val j]
      simp only [Fin.val_castSucc]
      split_ifs with hlt heq hle
      · -- j < R - 1
        rw [hπ2_val j]
        by_cases hjL : j.val < L
        · have hs1 : (⟨L, by omega⟩ : Fin (m + 1)).succAbove j = j.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by change j.val < L; exact hjL)
          have hs2 : (S.pos ℓ (Fin.last m)).succAbove j = j.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by change j.val < R; omega)
          have hs3 : (S.pos ℓ 0).succAbove j = j.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by change j.val < L; exact hjL)
          rw [hs1, hπ1_val j, hs2]
        · have hs1 : (⟨L, by omega⟩ : Fin (m + 1)).succAbove j = (⟨j.val + 1, by omega⟩ : Fin m).castSucc := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by change L ≤ j.val; omega)]; ext; simp
          have hs2 : (S.pos ℓ (Fin.last m)).succAbove ⟨j.val + 1, by omega⟩ = j.succ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by change j.val + 1 < R; omega)]; ext; simp
          rw [hs1, hπ1_val ⟨j.val + 1, by omega⟩, hs2]
          congr 1
      · -- j = R - 1
        have hs3 : (S.pos ℓ 0).succAbove j = S.pos ℓ (Fin.last m) := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by change L ≤ j.val; omega)]
          ext; simp [heq]; omega
        rw [hs3, pos, Equiv.apply_symm_apply]
      · -- R ≤ j ≤ m - 1
        have hjm : j.val - 1 < m := by omega
        have hcast : (⟨j.val - 1, by omega⟩ : Fin (m + 1)) = (⟨j.val - 1, hjm⟩ : Fin m).castSucc := rfl
        rw [hcast, hπ2_val ⟨j.val - 1, hjm⟩]
        have hs1 : (⟨L, by omega⟩ : Fin (m + 1)).succAbove ⟨j.val - 1, hjm⟩ = j.castSucc := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by change L ≤ j.val - 1; omega)]
          ext; simp; omega
        have hs2 : (S.pos ℓ (Fin.last m)).succAbove j = j.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by change R ≤ j.val; omega)
        have hs3 : (S.pos ℓ 0).succAbove j = j.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by change L ≤ j.val; omega)
        rw [hs1, hπ1_val j, hs2, hs3]
      · omega
  have h2 := sliceCols_valid_and_apply S0 (by omega : u0.val ≤ S0.N) le_rfl
  have hu0_eq : (⟨u0.val, by omega⟩ : Fin (S0.N + 1)) = u0 := Fin.ext rfl
  rw [hu0_eq, hperm0 ℓ u0 hcut0] at h2
  have h2_lift := validCols_and_applyCols_liftAtLast 0 (delElemPerm 0 (S.perm ℓ)) cs2 h2.1
  have hvalid : ValidCols (Equiv.refl (Fin (m + 1))) cs := by
    dsimp only [cs]
    rw [validCols_append, validCols_append, validCols_append]
    refine ⟨⟨⟨h1_lift.1, ?_⟩, ?_⟩, ?_⟩
    · rw [h1_lift.2]; exact hsw0.1
    · rw [applyCols_append _ _ _ h1_lift.1, h1_lift.2, hsw0.2]; exact hswL.1
    · rw [applyCols_append _ _ _ (by rw [validCols_append]; exact ⟨h1_lift.1, by rw [h1_lift.2]; exact hsw0.1⟩)]
      rw [applyCols_append _ _ _ h1_lift.1, h1_lift.2, hsw0.2, hπ3_eq]
      exact h2_lift.1
  have hend : ∀ i : Fin (m + 1), applyCols (Equiv.refl (Fin (m + 1))) cs i = Fin.rev i := by
    intro i
    dsimp only [cs]
    have hv12 : ValidCols (Equiv.refl (Fin (m + 1))) (cs1 ++ cs_sw0) := by
      rw [validCols_append]; exact ⟨h1_lift.1, by rw [h1_lift.2]; exact hsw0.1⟩
    have hv123 : ValidCols (Equiv.refl (Fin (m + 1))) (cs1 ++ cs_sw0 ++ cs_swL) := by
      rw [validCols_append]; exact ⟨hv12, by rw [applyCols_append _ _ _ h1_lift.1, h1_lift.2, hsw0.2]; exact hswL.1⟩
    rw [applyCols_append _ _ _ hv123, applyCols_append _ _ _ hv12, applyCols_append _ _ _ h1_lift.1]
    rw [h1_lift.2, hsw0.2, hπ3_eq, h2_lift.2, h2.2]
    have hS0_end : S0.perm ⟨S0.N, by omega⟩ = Fin.revPerm := by
      apply Equiv.ext; intro j; exact S0.hend j
    rw [hS0_end]
    exact liftAtLast_rev_zero i
  let S' : HalfPeriod (m + 1) := ofCols cs hvalid hend
  -- Compare inBand counts for all valid k
  have hinBand_L : ∀ k : ℕ, 2 * k + 2 < m + 1 → ∀ v : Fin SL.N, v.val < v0.val →
      inBand (m + 1) k (SL.col v) = true → inBand (m + 1) k (S.col (embL v)) = true := by
    intro k hk v hv hB
    have hlt_ℓ : (embL v).castSucc ≤ ℓ := by
      change (embL v).val ≤ ℓ.val; have := (hcutL v).mp hv; omega
    have hpos_ge : R ≤ (S.pos (embL v).castSucc (Fin.last m)).val := S.pos_last_anti hlt_ℓ
    rw [hcolL v] at hB
    simp only [inBand, decide_eq_true_eq] at hB ⊢
    split_ifs at hB with hlt
    · exact hB
    · rcases hdichotL v with h1' | h2'
      · exact (hlt h1').elim
      · omega
  have hinBand_0 : ∀ k : ℕ, 2 * k + 2 < m + 1 → ∀ u : Fin S0.N, u0.val ≤ u.val →
      inBand (m + 1) k (S0.col u) = true → inBand (m + 1) k (S.col (emb0 u)) = true := by
    intro k hk u hu hB
    have hge_ℓ : ℓ ≤ (emb0 u).castSucc := by
      change ℓ.val ≤ (emb0 u).val
      by_contra hlt; push Not at hlt; have := (hcut0 u).mpr hlt; omega
    have hpos_ge : L ≤ (S.pos (emb0 u).castSucc 0).val := S.pos_zero_mono hge_ℓ
    rw [hcol0 u] at hB
    simp only [inBand, decide_eq_true_eq] at hB ⊢
    split_ifs at hB with hlt
    · exact hB
    · rcases hdichot0 u with h1' | h2'
      · exact (hlt h1').elim
      · omega
  -- Split S.Nle k into 4 disjoint parts:
  -- (1) t < ℓ not involving last, (2) t < ℓ involving last, (3) t ≥ ℓ involving 0, (4) t ≥ ℓ not involving 0
  have hsplit_S : ∀ k : ℕ, 2 * k + 2 < m + 1 →
      S.Nle k =
        (Finset.univ.filter (fun v : Fin SL.N => 0 ≤ v.val ∧ v.val < v0.val ∧
          inBand (m + 1) k (S.col (embL v)) = true)).card +
        ((List.range' R (m - R)).filter (inBand (m + 1) k)).length +
        ((List.range' L (m - L)).filter (inBand (m + 1) k)).length +
        (Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
          inBand (m + 1) k (S.col (emb0 u)) = true)).card := by
    intro k hk
    rw [S.Nle_eq_card_inBand hk]
    let A1 := Finset.univ.filter (fun t : Fin S.N => t.val < ℓ.val ∧
      S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ ≠ Fin.last m ∧ inBand (m + 1) k (S.col t) = true)
    let A2 := Finset.univ.filter (fun t : Fin S.N => t.val < ℓ.val ∧
      S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last m ∧ inBand (m + 1) k (S.col t) = true)
    let B1 := Finset.univ.filter (fun t : Fin S.N => ℓ.val ≤ t.val ∧
      S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ = 0 ∧ inBand (m + 1) k (S.col t) = true)
    let B2 := Finset.univ.filter (fun t : Fin S.N => ℓ.val ≤ t.val ∧
      S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ ≠ 0 ∧ inBand (m + 1) k (S.col t) = true)
    have hd1 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [A1, A2, mem_filter] at h1 h2; exact h1.2.2.1 h2.2.2.1
    have hd2 : Disjoint (A1 ∪ A2) B1 := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [A1, A2, B1, mem_union, mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    have hd3 : Disjoint (A1 ∪ A2 ∪ B1) B2 := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [A1, A2, B1, B2, mem_union, mem_filter] at h1 h2
      rcases h1 with (h1 | h1) | h1
      · omega
      · omega
      · exact h2.2.2.1 h1.2.2.1
    have hunion : A1 ∪ A2 ∪ B1 ∪ B2 = Finset.univ.filter (fun t : Fin S.N => inBand (m + 1) k (S.col t) = true) := by
      ext t; simp only [A1, A2, B1, B2, mem_union, mem_filter, mem_univ, true_and]
      by_cases hlt : t.val < ℓ.val
      · have hnot : ¬ (ℓ.val ≤ t.val) := by omega
        by_cases hLm : S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last m <;> simp [hlt, hnot, hLm]
      · have hle : ℓ.val ≤ t.val := by omega
        by_cases h0 : S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ = 0 <;> simp [hlt, hle, h0]
    rw [← hunion, card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
    have hA1 : A1.card = (Finset.univ.filter (fun v : Fin SL.N => 0 ≤ v.val ∧ v.val < v0.val ∧
        inBand (m + 1) k (S.col (embL v)) = true)).card := by
      symm
      refine Finset.card_bij (fun v _ => embL v) ?_ ?_ ?_
      · intro v hv
        simp only [A1, mem_filter, mem_univ, true_and] at hv ⊢
        have hne := ((hrangeL (embL v)).mp ⟨v, rfl⟩).2
        exact ⟨(hcutL v).mp hv.2.1, hne, hv.2.2⟩
      · intro v1 _ v2 _ heq; exact embL.injective heq
      · intro t ht
        simp only [A1, mem_filter, mem_univ, true_and] at ht
        obtain ⟨v, rfl⟩ := (hrangeL t).mpr ⟨S.perm_left_ne_last t, ht.2.1⟩
        exact ⟨v, mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, (hcutL v).mpr ht.1, ht.2.2⟩, rfl⟩
    have hA2 : A2.card = ((List.range' R (m - R)).filter (inBand (m + 1) k)).length := by
      have hL_eq := S.last_swaps_filter_eq_range' (a := ⟨0, by omega⟩) (b := ℓ) (Nat.zero_le _) (inBand (m + 1) k)
      have hpos0 : (S.pos ⟨0, by omega⟩ (Fin.last m)).val = m := by rw [S.pos_start]; simp
      rw [hpos0] at hL_eq
      rw [← hL_eq]
      congr 1
    have hB1 : B1.card = ((List.range' L (m - L)).filter (inBand (m + 1) k)).length := by
      have hz := S.zero_swaps_filter_eq_range' (a := ℓ) (b := ⟨S.N, by omega⟩) (by change ℓ.val ≤ S.N; omega) (inBand (m + 1) k)
      have hposN : (S.pos ⟨S.N, by omega⟩ 0).val = m := by rw [S.pos_end]; simp [Fin.rev]
      rw [hposN] at hz
      rw [← hz]
      congr 1; ext t; simp [B1]
    have hB2 : B2.card = (Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
        inBand (m + 1) k (S.col (emb0 u)) = true)).card := by
      symm
      refine Finset.card_bij (fun u _ => emb0 u) ?_ ?_ ?_
      · intro u hu
        simp only [B2, mem_filter, mem_univ, true_and] at hu ⊢
        have hne := ((hrange0 (emb0 u)).mp ⟨u, rfl⟩).1
        have hge : ℓ.val ≤ (emb0 u).val := by
          by_contra hlt; push Not at hlt; have := (hcut0 u).mpr hlt; omega
        exact ⟨hge, hne, hu.2.2⟩
      · intro u1 _ u2 _ heq; exact emb0.injective heq
      · intro t ht
        simp only [B2, mem_filter, mem_univ, true_and] at ht
        obtain ⟨u, rfl⟩ := (hrange0 t).mpr ⟨ht.2.1, S.perm_right_ne_zero t⟩
        have hu_ge : u0.val ≤ u.val := by
          by_contra hlt; push Not at hlt; have := (hcut0 u).mp hlt; omega
        exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu_ge, u.isLt, ht.2.2⟩, rfl⟩
    rw [hA1, hA2, hB1, hB2]
  have hS'_eq : ∀ k : ℕ, 2 * k + 2 < m + 1 →
      S'.Nle k =
        (Finset.univ.filter (fun v : Fin SL.N => 0 ≤ v.val ∧ v.val < v0.val ∧
          inBand (m + 1) k (SL.col v) = true)).card +
        ((List.range' L (m - L)).filter (inBand (m + 1) k)).length +
        ((List.range' (R - 1) (m - R)).filter (inBand (m + 1) k)).length +
        (Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
          inBand (m + 1) k (S0.col u) = true)).card := by
    intro k hk
    rw [Nle_ofCols cs hvalid hend hk]
    dsimp only [cs, cs_swL]
    rw [List.filter_append, List.filter_append, List.filter_append,
      List.length_append, List.length_append, List.length_append]
    rw [List.filter_reverse, List.length_reverse]
    rw [filter_sliceCols SL (Nat.zero_le v0.val) (by omega) (inBand (m + 1) k)]
    rw [filter_sliceCols S0 (by omega : u0.val ≤ S0.N) le_rfl (inBand (m + 1) k)]
  -- Compare range' (R - 1) (m - R) vs range' R (m - R): replaces m - 1 by R - 1
  have hrange_cmp : ∀ P : ℕ → Bool,
      ((List.range' (R - 1) (m - R)).filter P).length + (if P (m - 1) = true then 1 else 0) =
      ((List.range' R (m - R)).filter P).length + (if P (R - 1) = true then 1 else 0) := by
    intro P
    have h1' : List.range' (R - 1) (m - R + 1) = (R - 1) :: List.range' R (m - R) := by
      rw [List.range'_succ]; congr 2; omega
    have h2' : List.range' (R - 1) (m - R + 1) = List.range' (R - 1) (m - R) ++ [m - 1] := by
      rw [List.range'_concat]; congr 1; simp; omega
    have heq : ((List.range' (R - 1) (m - R) ++ [m - 1]).filter P).length =
        (((R - 1) :: List.range' R (m - R)).filter P).length := by
      rw [← h2', h1']
    rw [List.filter_append, List.length_append, List.filter_cons] at heq
    cases hPm : P (m - 1) <;> cases hPR : P (R - 1) <;> simp [hPm, hPR] at heq ⊢ <;> omega
  have hle_all : leNle S' S := by
    intro k hk
    rw [hS'_eq k hk, hsplit_S k hk]
    have hsub1 : Finset.univ.filter (fun v : Fin SL.N => 0 ≤ v.val ∧ v.val < v0.val ∧
          inBand (m + 1) k (SL.col v) = true) ⊆
        Finset.univ.filter (fun v : Fin SL.N => 0 ≤ v.val ∧ v.val < v0.val ∧
          inBand (m + 1) k (S.col (embL v)) = true) := by
      intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨hv.1, hv.2.1, hinBand_L k hk v hv.2.1 hv.2.2⟩
    have hsub2 : Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
          inBand (m + 1) k (S0.col u) = true) ⊆
        Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
          inBand (m + 1) k (S.col (emb0 u)) = true) := by
      intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨hu.1, hu.2.1, hinBand_0 k hk u hu.1 hu.2.2⟩
    have hc1 := Finset.card_le_card hsub1
    have hc2 := Finset.card_le_card hsub2
    have hrc := hrange_cmp (inBand (m + 1) k)
    have hPm : inBand (m + 1) k (m - 1) = true := by
      simp only [inBand, decide_eq_true_eq]; right; omega
    simp only [hPm, ↓reduceIte] at hrc
    split_ifs at hrc <;> omega
  -- For k = 0, S'.Nle 0 < S.Nle 0!
  have hk0 : 2 * 0 + 2 < m + 1 := by omega
  have heq0 := hmin S' hle_all 0 hk0
  rw [hS'_eq 0 hk0, hsplit_S 0 hk0] at heq0
  have hsub1 : Finset.univ.filter (fun v : Fin SL.N => 0 ≤ v.val ∧ v.val < v0.val ∧
        inBand (m + 1) 0 (SL.col v) = true) ⊆
      Finset.univ.filter (fun v : Fin SL.N => 0 ≤ v.val ∧ v.val < v0.val ∧
        inBand (m + 1) 0 (S.col (embL v)) = true) := by
    intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact ⟨hv.1, hv.2.1, hinBand_L 0 hk0 v hv.2.1 hv.2.2⟩
  have hsub2 : Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
        inBand (m + 1) 0 (S0.col u) = true) ⊆
      Finset.univ.filter (fun u : Fin S0.N => u0.val ≤ u.val ∧ u.val < S0.N ∧
        inBand (m + 1) 0 (S.col (emb0 u)) = true) := by
    intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact ⟨hu.1, hu.2.1, hinBand_0 0 hk0 u hu.1 hu.2.2⟩
  have hc1 := Finset.card_le_card hsub1
  have hc2 := Finset.card_le_card hsub2
  have hrc := hrange_cmp (inBand (m + 1) 0)
  have hPm : inBand (m + 1) 0 (m - 1) = true := by simp only [inBand, decide_eq_true_eq]; right; omega
  have hPR : inBand (m + 1) 0 (R - 1) = false := by
    simp only [inBand, decide_eq_false_iff_not]
    have hLdef : L = (S.pos ℓ 0).val := rfl
    have hRdef : R = (S.pos ℓ (Fin.last m)).val := rfl
    omega
  simp only [hPm, hPR, ↓reduceIte, Bool.false_eq_true] at hrc
  omega

/-- Claim 1 of Lemma 4: in any `≼`-minimal `S : HalfPeriod (m + 1)` (`3 ≤ m`),
elements `0` and `Fin.last m` swap at column `0` or column `m - 1`. -/
private theorem minimal_swap_first_last {m : ℕ} (hm : 3 ≤ m) (S : HalfPeriod (m + 1)) (hmin : IsMinimal S) :
    ∃ t : Fin S.N, (S.col t = 0 ∨ S.col t = m - 1) ∧
      S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ = 0 ∧
      S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last m := by
  -- Helper: if 0 reaches m / 2 at time ℓ while Fin.last m is still > m / 2, they swap at m - 1.
  have hcase : ∀ (T : HalfPeriod (m + 1)), IsMinimal T →
      (∃ ℓ : Fin (T.N + 1), m / 2 ≤ (T.pos ℓ 0).val ∧ (T.pos ℓ 0).val < (T.pos ℓ (Fin.last m)).val) →
      ∃ t : Fin T.N, T.col t = m - 1 ∧
        T.perm t.castSucc ⟨T.col t, by have := T.hcol t; omega⟩ = 0 ∧
        T.perm t.castSucc ⟨T.col t + 1, T.hcol t⟩ = Fin.last m := by
    intro T hTmin ⟨ℓ, hL, hLR⟩
    have hR_m : (T.pos ℓ (Fin.last m)).val = m := last_at_end_at_half hm T hTmin ℓ hL hLR
    have hno := no_right_swap_after_half T hTmin ℓ hL
    -- Find the unique step t where 0 swaps at column m - 1 (moving from m - 1 to m)
    have hstep_up : ∀ u : Fin T.N, (T.pos u.succ 0).val ≤ (T.pos u.castSucc 0).val + 1 := by
      intro u
      by_cases h0 : T.perm u.castSucc ⟨T.col u, by have := T.hcol u; omega⟩ = 0
      · obtain ⟨h1, h2⟩ := (T.pos_zero_step u).1 h0; omega
      · have h2 := (T.pos_zero_step u).2 h0; rw [h2]; omega
    have hℓ_le : (T.pos ⟨ℓ.val, by omega⟩ 0).val ≤ m - 1 := by
      have : (⟨ℓ.val, by omega⟩ : Fin (T.N + 1)) = ℓ := Fin.ext rfl
      rw [this]; omega
    have hN_gt : m - 1 < (T.pos ⟨T.N, by omega⟩ 0).val := by
      rw [T.pos_end]; simp [Fin.rev]; omega
    obtain ⟨t, ht1, _, htc1, htc2⟩ :=
      first_crossing_up_ivl (fun i => (T.pos i 0).val) hstep_up (by omega) le_rfl hℓ_le hN_gt
    have h0 : T.perm t.castSucc ⟨T.col t, by have := T.hcol t; omega⟩ = 0 := by
      by_contra hne
      have := (T.pos_zero_step t).2 hne
      rw [this] at htc2; omega
    obtain ⟨hcol_eq, _⟩ := (T.pos_zero_step t).1 h0
    have hcol : T.col t = m - 1 := by omega
    -- Show Fin.last m is still at position m at t.castSucc
    have hlast_stays : ∀ u : Fin (T.N + 1), ℓ ≤ u → u ≤ t.castSucc →
        (T.pos u (Fin.last m)).val = m := by
      suffices ∀ d : ℕ, ∀ (hd : ℓ.val + d ≤ t.val),
          (T.pos ⟨ℓ.val + d, by omega⟩ (Fin.last m)).val = m by
        intro u hu1 hu2
        change ℓ.val ≤ u.val at hu1
        change u.val ≤ t.val at hu2
        have := this (u.val - ℓ.val) (by omega)
        have heq : (⟨ℓ.val + (u.val - ℓ.val), by omega⟩ : Fin (T.N + 1)) = u := by ext; simp; omega
        rwa [heq] at this
      intro d
      induction d with
      | zero =>
        intro _
        have : (⟨ℓ.val + 0, by omega⟩ : Fin (T.N + 1)) = ℓ := by ext; simp
        rw [this]; exact hR_m
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        let u : Fin T.N := ⟨ℓ.val + d, by omega⟩
        have hcast : u.castSucc = ⟨ℓ.val + d, by omega⟩ := rfl
        have hsucc : u.succ = ⟨ℓ.val + (d + 1), by omega⟩ := by ext; simp [u]; omega
        rw [← hsucc]
        by_cases hLsw : T.perm u.castSucc ⟨T.col u + 1, T.hcol u⟩ = Fin.last m
        · exfalso
          obtain ⟨hu_pos, _⟩ := (T.pos_last_step u).1 hLsw
          rw [hcast] at hu_pos
          have hu_col : T.col u = m - 1 := by omega
          by_cases hu0 : T.perm u.castSucc ⟨T.col u, by have := T.hcol u; omega⟩ = 0
          · obtain ⟨_, hu0_succ⟩ := (T.pos_zero_step u).1 hu0
            have hle_t : u.succ ≤ t.castSucc := by change ℓ.val + d + 1 ≤ t.val; omega
            have := T.pos_zero_mono hle_t
            omega
          · have hlt := hno u (by simp [u]) hu0
            have := (T.pos u.castSucc 0).isLt
            omega
        · rw [(T.pos_last_step u).2 hLsw, hcast]; exact hprev
    have hlast_t : T.pos t.castSucc (Fin.last m) = ⟨T.col t + 1, T.hcol t⟩ := by
      ext; rw [hlast_stays t.castSucc ht1 le_rfl]; simp [hcol]; omega
    have hperm_last : T.perm t.castSucc ⟨T.col t + 1, T.hcol t⟩ = Fin.last m := by
      rw [← hlast_t, pos, Equiv.apply_symm_apply]
    exact ⟨t, hcol, h0, hperm_last⟩
  -- Find first time 0 reaches m / 2 and first time Fin.last m reaches m - m / 2
  have hstep_up : ∀ u : Fin S.N, (S.pos u.succ 0).val ≤ (S.pos u.castSucc 0).val + 1 := by
    intro u
    by_cases h0 : S.perm u.castSucc ⟨S.col u, by have := S.hcol u; omega⟩ = 0
    · obtain ⟨h1, h2⟩ := (S.pos_zero_step u).1 h0; omega
    · have h2 := (S.pos_zero_step u).2 h0; rw [h2]; omega
  have h0_start : (S.pos ⟨0, by omega⟩ 0).val ≤ m / 2 - 1 := by rw [S.pos_start]; simp
  have h0_end : m / 2 - 1 < (S.pos ⟨S.N, by omega⟩ 0).val := by rw [S.pos_end]; simp [Fin.rev]; omega
  obtain ⟨u0, _, hu0_succ, hu0_min⟩ := first_crossing_up (fun i => (S.pos i 0).val) hstep_up h0_start h0_end
  have hpos_u0 : (S.pos u0.succ 0).val = m / 2 := by omega
  by_cases hcmp : m / 2 < (S.pos u0.succ (Fin.last m)).val
  · obtain ⟨t, hcol, h0, hL⟩ := hcase S hmin ⟨u0.succ, by omega, by omega⟩
    exact ⟨t, Or.inr hcol, h0, hL⟩
  · -- Fin.last m already reached ≤ m / 2 by u0.succ, so in S.rev, 0 reaches m / 2 before Fin.last m!
    have hstep_up_rev : ∀ u : Fin S.rev.N, (S.rev.pos u.succ 0).val ≤ (S.rev.pos u.castSucc 0).val + 1 := by
      intro u
      by_cases h0 : S.rev.perm u.castSucc ⟨S.rev.col u, by have := S.rev.hcol u; omega⟩ = 0
      · obtain ⟨h1, h2⟩ := (S.rev.pos_zero_step u).1 h0; omega
      · have h2 := (S.rev.pos_zero_step u).2 h0; rw [h2]; omega
    have hrev_start : (S.rev.pos ⟨0, by omega⟩ 0).val ≤ m / 2 - 1 := by rw [S.rev.pos_start]; simp
    have hrev_end : m / 2 - 1 < (S.rev.pos ⟨S.rev.N, by omega⟩ 0).val := by
      rw [S.rev.pos_end]; simp [Fin.rev]; omega
    obtain ⟨u1, _, hu1_succ, _⟩ :=
      first_crossing_up (fun i => (S.rev.pos i 0).val) hstep_up_rev hrev_start hrev_end
    have hpos_u1_rev : (S.rev.pos u1.succ 0).val = m / 2 := by omega
    have hu1_le_u0 : u1.val < u0.val + 1 := by
      by_contra hge; push Not at hge
      have hle : u0.succ ≤ u1.castSucc := by change u0.val + 1 ≤ u1.val; omega
      have hmono := S.rev.pos_zero_mono hle
      have hrev0 : (S.rev.pos u0.succ 0).val = m - (S.pos u0.succ (Fin.last m)).val := by
        rw [S.pos_rev]; simp [Fin.rev]; rfl
      have hu1_cast : (S.rev.pos u1.castSucc 0).val ≤ m / 2 - 1 := by omega
      -- Wait: u1 was obtained from first_crossing_up, so pos u1.castSucc 0 = m/2 - 1
      omega
    have hu1_lt_u0 : u1.succ ≤ u0.castSucc ∨ u1.succ = u0.succ := by
      change u1.val + 1 ≤ u0.val ∨ u1.succ = u0.succ
      rcases lt_or_eq_of_le (show u1.val + 1 ≤ u0.val + 1 by omega) with hlt | heq
      · exact Or.inl (by omega)
      · exact Or.inr (Fin.ext heq)
    have hrev_last : m / 2 < (S.rev.pos u1.succ (Fin.last m)).val := by
      have hpos_r : S.rev.pos u1.succ (Fin.last m) = Fin.rev (S.pos u1.succ (Fin.rev (Fin.last m))) :=
        S.pos_rev u1.succ (Fin.last m)
      rw [hpos_r]
      have hrev_last_eq : Fin.rev (Fin.last m) = 0 := by ext; simp [Fin.rev]
      rw [hrev_last_eq]
      simp only [Fin.val_rev]
      rcases hu1_lt_u0 with hle | heq
      · have h0_le : (S.pos u1.succ 0).val ≤ m / 2 - 1 := by
          have := hu0_min u1.succ (by change u1.val + 1 ≤ u0.val; exact hle)
          omega
        omega
      · rw [heq] at hpos_u1_rev ⊢
        rw [S.pos_rev] at hpos_u1_rev
        have hrev0 : Fin.rev (0 : Fin (m + 1)) = Fin.last m := by ext; simp [Fin.rev]
        rw [hrev0] at hpos_u1_rev
        simp only [Fin.val_rev] at hpos_u1_rev
        -- At u0.succ, pos 0 = m / 2 and pos (last m) = m - m / 2, and they are distinct!
        have hne : S.pos u0.succ 0 ≠ S.pos u0.succ (Fin.last m) := fun h => by
          have := (S.perm u0.succ).symm.injective h
          have := congrArg Fin.val this; simp at this; omega
        have hval_ne : (S.pos u0.succ 0).val ≠ (S.pos u0.succ (Fin.last m)).val :=
          fun h => hne (Fin.ext h)
        omega
    obtain ⟨t, hcol, h0, hL⟩ := hcase S.rev hmin.rev ⟨u1.succ, by omega, by omega⟩
    let t' : Fin S.N := t
    have hcol_t : m + 1 - 2 - S.col t' = m - 1 := hcol
    refine ⟨t', Or.inl ?_, ?_, ?_⟩
    · have := S.hcol t'; omega
    · have hcr1 : Fin.rev (⟨S.rev.col t + 1, S.rev.hcol t⟩ : Fin (m + 1)) =
          ⟨S.col t', by have := S.hcol t'; omega⟩ := by
        ext; simp only [Fin.val_rev]; have : S.rev.col t = m + 1 - 2 - S.col t' := rfl; have := S.hcol t'; omega
      have hL' : Fin.rev (S.perm t'.castSucc (Fin.rev ⟨S.rev.col t + 1, S.rev.hcol t⟩)) = Fin.last m := hL
      rw [hcr1] at hL'
      have := congrArg Fin.rev hL'
      simp only [Fin.rev_rev] at this
      rw [this]; ext; simp [Fin.rev]
    · have hcr : Fin.rev (⟨S.rev.col t, by have := S.rev.hcol t; omega⟩ : Fin (m + 1)) =
          ⟨S.col t' + 1, S.hcol t'⟩ := by
        ext; simp only [Fin.val_rev]; have : S.rev.col t = m + 1 - 2 - S.col t' := rfl; have := S.hcol t'; omega
      have h0' : Fin.rev (S.perm t'.castSucc (Fin.rev ⟨S.rev.col t, by have := S.rev.hcol t; omega⟩)) = 0 := h0
      rw [hcr] at h0'
      have := congrArg Fin.rev h0'
      simp only [Fin.rev_rev] at this
      rw [this]; ext; simp [Fin.rev]

end LeapsInBounds.Proofs.RectilinearCrossingKEdge.HalfPeriod

namespace LeapsInBounds.Proofs.RectilinearCrossingKEdge.HalfPeriod

open RectilinearCrossing RectilinearCrossingKEdge Finset

private theorem N_pos_of_two_le {n : ℕ} (S : HalfPeriod n) (hn : 2 ≤ n) : 0 < S.N := by
  have h1 := S.N_eq_choose
  have h2 := Nat.choose_le_choose 2 hn
  norm_num at h2
  omega

/-- Iterated cyclic shift `shiftN S hn d` (`d` steps). -/
private def shiftN {n : ℕ} (S : HalfPeriod n) (hn : 2 ≤ n) : ℕ → HalfPeriod n
  | 0 => S
  | d + 1 => (shiftN S hn d).shift (N_pos_of_two_le _ hn)

private theorem shiftN_N {n : ℕ} (S : HalfPeriod n) (hn : 2 ≤ n) (d : ℕ) :
    (S.shiftN hn d).N = S.N := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

private theorem Nle_shiftN {n : ℕ} (S : HalfPeriod n) (hn : 2 ≤ n) (d : ℕ)
    {k : ℕ} (hk : 2 * k + 2 < n) :
    (S.shiftN hn d).Nle k = S.Nle k := by
  induction d with
  | zero => rfl
  | succ d ih => rw [shiftN, Nle_shift _ _ hk, ih]

private theorem IsMinimal.shiftN {n : ℕ} {S : HalfPeriod n} (h : IsMinimal S)
    (hn : 2 ≤ n) (d : ℕ) : IsMinimal (S.shiftN hn d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.shift (N_pos_of_two_le _ hn)

/-- Explicit column formula for `shiftN S hn d` (`d ≤ S.N`). -/
private theorem shiftN_col {n : ℕ} (S : HalfPeriod n) (hn : 2 ≤ n) {d : ℕ} (hd : d ≤ S.N)
    (t : Fin (S.shiftN hn d).N) :
    (S.shiftN hn d).col t =
      if h : t.val + d < S.N then S.col ⟨t.val + d, h⟩
      else n - 2 - S.col ⟨t.val + d - S.N, by have := lt_of_lt_of_eq t.isLt (shiftN_N S hn d); omega⟩ := by
  induction d with
  | zero =>
    have ht : t.val < S.N := by simpa [shiftN] using t.isLt
    dsimp only [shiftN]; simp only [add_zero, ht, ↓reduceDIte]; rfl
  | succ d ih =>
    have hN' : (S.shiftN hn d).N = S.N := shiftN_N S hn d
    have ht_lt : t.val < S.N := lt_of_lt_of_eq t.isLt (shiftN_N S hn (d + 1))
    dsimp only [shiftN, shift]
    split_ifs with h1 h2
    · have ih1 := ih (by omega) ⟨t.val + 1, h1⟩
      have hlt' : t.val + 1 + d < S.N := by omega
      simp only [hlt', ↓reduceDIte] at ih1
      rw [ih1]; congr 1; ext; simp; omega
    · have ih1 := ih (by omega) ⟨t.val + 1, h1⟩
      have hnot : ¬ (t.val + 1 + d < S.N) := by omega
      simp only [hnot, ↓reduceDIte] at ih1
      rw [ih1]; congr 2; ext; simp; omega
    · omega
    · have ih0 := ih (by omega) ⟨0, by omega⟩
      have h0lt : 0 + d < S.N := by omega
      simp only [h0lt, ↓reduceDIte] at ih0
      rw [ih0]
      have hteq : t.val + 1 = S.N := by omega
      congr 2; ext; simp; omega

/-- Explicit permutation formula for `shiftN S hn d` (`d ≤ S.N`). -/
private theorem shiftN_perm {n : ℕ} (S : HalfPeriod n) (hn : 2 ≤ n) {d : ℕ} (hd : d ≤ S.N)
    (t : Fin ((S.shiftN hn d).N + 1)) :
    (S.shiftN hn d).perm t =
      if h : t.val + d ≤ S.N then
        (S.perm ⟨t.val + d, by omega⟩).trans (S.perm ⟨d, by omega⟩).symm
      else
        Fin.revPerm.trans ((S.perm ⟨t.val + d - S.N, by have := lt_of_lt_of_eq t.isLt (congrArg (· + 1) (shiftN_N S hn d)); omega⟩).trans
          (S.perm ⟨d, by omega⟩).symm) := by
  induction d with
  | zero =>
    have ht : t.val ≤ S.N := by have := t.isLt; simp [shiftN] at this; omega
    simp only [shiftN, add_zero, ht, ↓reduceDIte, S.hstart, Equiv.refl_symm, Equiv.trans_refl]; rfl
  | succ d ih =>
    have hN' : (S.shiftN hn d).N = S.N := shiftN_N S hn d
    have ht_le : t.val ≤ S.N := by have := lt_of_lt_of_eq t.isLt (congrArg (· + 1) (shiftN_N S hn (d + 1))); omega
    have hperm1_d : (S.shiftN hn d).perm ⟨1, by omega⟩ =
        (S.perm ⟨d + 1, by omega⟩).trans (S.perm ⟨d, by omega⟩).symm := by
      have h := ih (by omega) ⟨1, by omega⟩
      have hle : 1 + d ≤ S.N := by omega
      simp only [hle, ↓reduceDIte] at h
      rw [h]; congr 2; ext; simp; omega
    let S_d := S.shiftN hn d
    have hSd_N : S_d.N = S.N := hN'
    have hNd_pos : 0 < S_d.N := N_pos_of_two_le S_d hn
    let c0 : Fin n := ⟨S_d.col ⟨0, hNd_pos⟩, by have := S_d.hcol ⟨0, hNd_pos⟩; omega⟩
    let c01 : Fin n := ⟨S_d.col ⟨0, hNd_pos⟩ + 1, S_d.hcol ⟨0, hNd_pos⟩⟩
    have hswap_eq : Equiv.swap c0 c01 = S_d.perm ⟨1, by omega⟩ := by
      have hst := (S_d.hstep ⟨0, hNd_pos⟩).2
      have hcast : (⟨0, hNd_pos⟩ : Fin S_d.N).castSucc = ⟨0, by omega⟩ := rfl
      have hsucc : (⟨0, hNd_pos⟩ : Fin S_d.N).succ = ⟨1, by omega⟩ := rfl
      rw [hcast, hsucc, S_d.hstart, Equiv.trans_refl] at hst
      exact hst.symm
    have hτ_comp : ((S.perm ⟨d, by omega⟩).symm).trans (Equiv.swap c0 c01) =
        (S.perm ⟨d + 1, by omega⟩).symm := by
      rw [hswap_eq, hperm1_d]
      have hinv : (S.perm ⟨d + 1, by omega⟩).trans (S.perm ⟨d, by omega⟩).symm =
          ((S.perm ⟨d + 1, by omega⟩).trans (S.perm ⟨d, by omega⟩).symm).symm := by
        rw [← hperm1_d, ← hswap_eq, Equiv.symm_swap]
      rw [hinv, Equiv.symm_trans, Equiv.symm_symm, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
    change (if ht : t.val < S_d.N then
        (S_d.perm ⟨t.val + 1, by omega⟩).trans (Equiv.swap c0 c01) else Fin.revPerm) = _
    split_ifs with ht hle
    · have ih_t := ih (by omega) ⟨t.val + 1, by omega⟩
      have hle' : t.val + 1 + d ≤ S.N := by omega
      simp only [hle', ↓reduceDIte] at ih_t
      rw [ih_t, Equiv.trans_assoc, hτ_comp]
      congr 2; ext; simp; omega
    · have ih_t := ih (by omega) ⟨t.val + 1, by omega⟩
      have hnot' : ¬ (t.val + 1 + d ≤ S.N) := by omega
      simp only [hnot', ↓reduceDIte] at ih_t
      rw [ih_t, Equiv.trans_assoc, Equiv.trans_assoc, hτ_comp]
      congr 3; ext; simp; omega
    · omega
    · have hteq : t.val = S.N := by omega
      have hfin : (⟨t.val + (d + 1) - S.N, by omega⟩ : Fin (S.N + 1)) = ⟨d + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hfin, Equiv.self_trans_symm, Equiv.trans_refl]

/-- Helper: if `0` and `Fin.last m` swap at column `0` at step `t1`, then `t1` is the unique
swap at column `0`, `0` stays at `0` before `t1`, and `Fin.last m` stays at `0` after `t1`. -/
private theorem unique_col_zero_of_swap_first_last {m : ℕ} (S : HalfPeriod (m + 1)) (t1 : Fin S.N)
    (hcol : S.col t1 = 0)
    (h0 : S.perm t1.castSucc ⟨0, by omega⟩ = 0)
    (hL : S.perm t1.castSucc ⟨1, by have := S.hcol t1; omega⟩ = Fin.last m) :
    (∀ u : Fin (S.N + 1), u ≤ t1.castSucc → S.pos u 0 = 0) ∧
    (∀ u : Fin (S.N + 1), t1.succ ≤ u → S.pos u (Fin.last m) = 0) ∧
    (∀ t : Fin S.N, S.col t = 0 ↔ t = t1) := by
  have hpos_t1_0 : S.pos t1.castSucc 0 = 0 := by
    unfold pos; rw [Equiv.symm_apply_eq]; exact h0.symm
  have hpos_t1_L : S.pos t1.succ (Fin.last m) = 0 := by
    have hL' : S.perm t1.castSucc ⟨S.col t1 + 1, S.hcol t1⟩ = Fin.last m := by
      convert hL using 2; ext; simp [hcol]
    have ⟨_, h2⟩ := (S.pos_last_step t1).1 hL'
    ext; simp [h2, hcol]
  have hbefore : ∀ u : Fin (S.N + 1), u ≤ t1.castSucc → S.pos u 0 = 0 := by
    intro u hu
    have hle := S.pos_zero_mono hu
    rw [hpos_t1_0] at hle
    ext; simp at hle ⊢; omega
  have hafter : ∀ u : Fin (S.N + 1), t1.succ ≤ u → S.pos u (Fin.last m) = 0 := by
    intro u hu
    have hle := S.pos_last_anti hu
    rw [hpos_t1_L] at hle
    ext; simp at hle ⊢; omega
  refine ⟨hbefore, hafter, fun t => ⟨fun hct => ?_, fun h => h ▸ hcol⟩⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos_t : S.pos t.castSucc 0 = 0 := hbefore t.castSucc (le_of_lt hlt)
    have hperm_t : S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ = 0 := by
      have : (⟨S.col t, by have := S.hcol t; omega⟩ : Fin (m + 1)) = S.pos t.castSucc 0 := by
        rw [hpos_t]; ext; simp [hct]
      rw [this, pos, Equiv.apply_symm_apply]
    have ⟨_, hsucc_pos⟩ := (S.pos_zero_step t).1 hperm_t
    have hpos_succ : S.pos t.succ 0 = 0 := hbefore t.succ hlt
    rw [hpos_succ] at hsucc_pos; simp at hsucc_pos
  · have hpos_t : S.pos t.castSucc (Fin.last m) = 0 := hafter t.castSucc hgt
    have hperm_t : S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ = Fin.last m := by
      have : (⟨S.col t, by have := S.hcol t; omega⟩ : Fin (m + 1)) = S.pos t.castSucc (Fin.last m) := by
        rw [hpos_t]; ext; simp [hct]
      rw [this, pos, Equiv.apply_symm_apply]
    exact S.perm_left_ne_last t hperm_t

/-- Dual of `unique_col_zero_of_swap_first_last`: if `0` and `Fin.last m` swap at column `m - 1`
at step `t2`, then `t2` is the unique swap at column `m - 1`. -/
private theorem unique_col_last_of_swap_first_last {m : ℕ} (S : HalfPeriod (m + 1)) (t2 : Fin S.N)
    (hcol : S.col t2 = m - 1)
    (h0 : S.perm t2.castSucc ⟨m - 1, by have := S.hcol t2; omega⟩ = 0)
    (hL : S.perm t2.castSucc ⟨m, by omega⟩ = Fin.last m) :
    ∀ t : Fin S.N, S.col t = m - 1 ↔ t = t2 := by
  have hpos_t2_L : S.pos t2.castSucc (Fin.last m) = Fin.last m := by
    unfold pos; rw [Equiv.symm_apply_eq]; exact hL.symm
  have hpos_t2_0 : S.pos t2.succ 0 = Fin.last m := by
    have h0' : S.perm t2.castSucc ⟨S.col t2, by have := S.hcol t2; omega⟩ = 0 := by
      convert h0 using 2; ext; simp [hcol]
    have ⟨_, h2⟩ := (S.pos_zero_step t2).1 h0'
    ext; simp [h2, hcol]; have := S.hcol t2; omega
  intro t
  refine ⟨fun hct => ?_, fun h => h ▸ hcol⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hge := S.pos_last_anti (le_of_lt hlt : t.castSucc ≤ t2.castSucc)
    rw [hpos_t2_L] at hge
    have hpos_t : S.pos t.castSucc (Fin.last m) = Fin.last m := by
      ext; have := (S.pos t.castSucc (Fin.last m)).isLt; simp at hge ⊢; omega
    have hperm_t : S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last m := by
      have : (⟨S.col t + 1, S.hcol t⟩ : Fin (m + 1)) = S.pos t.castSucc (Fin.last m) := by
        rw [hpos_t]; ext; simp [hct]; have := S.hcol t; omega
      rw [this, pos, Equiv.apply_symm_apply]
    have ⟨_, hsucc_pos⟩ := (S.pos_last_step t).1 hperm_t
    have hge2 := S.pos_last_anti (show t.succ ≤ t2.castSucc from hlt)
    rw [hpos_t2_L] at hge2; simp at hge2; omega
  · have hge := S.pos_zero_mono (show t2.succ ≤ t.castSucc from hgt)
    rw [hpos_t2_0] at hge
    have hpos_t : S.pos t.castSucc 0 = Fin.last m := by
      ext; have := (S.pos t.castSucc 0).isLt; simp at hge ⊢; omega
    have hperm_t : S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = 0 := by
      have : (⟨S.col t + 1, S.hcol t⟩ : Fin (m + 1)) = S.pos t.castSucc 0 := by
        rw [hpos_t]; ext; simp [hct]; have := S.hcol t; omega
      rw [this, pos, Equiv.apply_symm_apply]
    exact S.perm_right_ne_zero t hperm_t

/-- Lemma 4 of Ábrego et al. (2007): every `≼`-minimal `HalfPeriod (m + 1)` (`3 ≤ m`) has
(up to `rev`) three extreme elements `0`, `q`, `Fin.last m` swapping at columns `0` and `m - 1`
at unique steps `t0 < t1 < t2`. -/
private theorem minimal_three_extreme {m : ℕ} (hm : 3 ≤ m) (S0 : HalfPeriod (m + 1)) (hmin0 : IsMinimal S0) :
    ∃ (S : HalfPeriod (m + 1)),
      IsMinimal S ∧
      (∀ k, 2 * k + 2 < m + 1 → S.Nle k = S0.Nle k) ∧
      ∃ (t0 t1 t2 : Fin S.N) (q : Fin (m + 1)),
        t0.val < t1.val ∧ t1.val < t2.val ∧
        q ≠ 0 ∧ q ≠ Fin.last m ∧
        S.col t0 = m - 1 ∧
        S.perm t0.castSucc ⟨m - 1, by omega⟩ = q ∧
        S.perm t0.castSucc ⟨m, by omega⟩ = Fin.last m ∧
        S.col t1 = 0 ∧
        S.perm t1.castSucc ⟨0, by omega⟩ = 0 ∧
        S.perm t1.castSucc ⟨1, by omega⟩ = Fin.last m ∧
        S.col t2 = m - 1 ∧
        S.perm t2.castSucc ⟨m - 1, by omega⟩ = 0 ∧
        S.perm t2.castSucc ⟨m, by omega⟩ = q ∧
        (∀ t : Fin S.N, S.col t = 0 ↔ t = t1) ∧
        (∀ t : Fin S.N, S.col t = m - 1 ↔ t = t0 ∨ t = t2) := by
  -- Step 1: Pass to S = S0 or S = S0.rev so 0 and Fin.last m swap at column 0 at some step t1.
  have hstep1 : ∃ (S : HalfPeriod (m + 1)),
      IsMinimal S ∧
      (∀ k, 2 * k + 2 < m + 1 → S.Nle k = S0.Nle k) ∧
      ∃ t1 : Fin S.N, S.col t1 = 0 ∧
        S.perm t1.castSucc ⟨0, by omega⟩ = 0 ∧
        S.perm t1.castSucc ⟨1, by omega⟩ = Fin.last m := by
    obtain ⟨t, hcol, h0, hL⟩ := minimal_swap_first_last hm S0 hmin0
    rcases hcol with hcol0 | hcolm
    · refine ⟨S0, hmin0, fun _ _ => rfl, t, hcol0, ?_, ?_⟩
      · convert h0 using 2; ext; simp [hcol0]
      · convert hL using 2; ext; simp [hcol0]
    · refine ⟨S0.rev, hmin0.rev, fun k hk => S0.Nle_rev hk, t, ?_, ?_, ?_⟩
      · change m + 1 - 2 - S0.col t = 0; omega
      · change Fin.rev (S0.perm t.castSucc (Fin.rev ⟨0, by omega⟩)) = 0
        have hr : Fin.rev (⟨0, by omega⟩ : Fin (m + 1)) = ⟨S0.col t + 1, S0.hcol t⟩ := by
          ext; simp [Fin.rev, hcolm]; omega
        rw [hr, hL]; ext; simp [Fin.rev]
      · change Fin.rev (S0.perm t.castSucc (Fin.rev ⟨1, by omega⟩)) = Fin.last m
        have hr : Fin.rev (⟨1, by omega⟩ : Fin (m + 1)) = ⟨S0.col t, by have := S0.hcol t; omega⟩ := by
          ext; simp [Fin.rev, hcolm]
        rw [hr, h0]; ext; simp [Fin.rev]
  obtain ⟨S, hmin, hNle_eq, t1, hcol1, h0_1, hL_1⟩ := hstep1
  obtain ⟨h0_before1, hL_after1, hcol0_iff⟩ := unique_col_zero_of_swap_first_last S t1 hcol1 h0_1 hL_1
  have hn2 : 2 ≤ m + 1 := by omega
  -- Step 2: Shift by t1.val + 1 to find t0 < t1 and q
  let S1 := S.shiftN hn2 (t1.val + 1)
  have hS1_min : IsMinimal S1 := hmin.shiftN hn2 (t1.val + 1)
  have hS1_N : S1.N = S.N := shiftN_N S hn2 (t1.val + 1)
  have hperm1_0 : S.perm t1.succ ⟨0, by omega⟩ = Fin.last m := by
    have := hL_after1 t1.succ le_rfl
    have : (⟨0, by omega⟩ : Fin (m + 1)) = S.pos t1.succ (Fin.last m) := by rw [this]; rfl
    rw [this, pos, Equiv.apply_symm_apply]
  have hperm1_1 : S.perm t1.succ ⟨1, by omega⟩ = 0 := by
    have h0' : S.perm t1.castSucc ⟨S.col t1, by have := S.hcol t1; omega⟩ = 0 := by
      convert h0_1 using 2; ext; simp [hcol1]
    have ⟨_, h2⟩ := (S.pos_zero_step t1).1 h0'
    have : (⟨1, by omega⟩ : Fin (m + 1)) = S.pos t1.succ 0 := by ext; simp [h2, hcol1]
    rw [this, pos, Equiv.apply_symm_apply]
  let q : Fin (m + 1) := S.perm t1.succ (Fin.last m)
  have hq_ne_L : q ≠ Fin.last m := by
    intro h
    have := (S.perm t1.succ).injective (h.trans hperm1_0.symm)
    have := congrArg Fin.val this; simp at this; omega
  have hq_ne_0 : q ≠ 0 := by
    intro h
    have := (S.perm t1.succ).injective (h.trans hperm1_1.symm)
    have := congrArg Fin.val this; simp at this; omega
  obtain ⟨u1, hu1_col, hu1_0, hu1_L⟩ := minimal_swap_first_last hm S1 hS1_min
  -- u1 must wrap around (S.N ≤ u1.val + (t1.val + 1)), else Fin.last m swaps after t1!
  have hu1_wrap : S.N ≤ u1.val + (t1.val + 1) := by
    by_contra hlt; push Not at hlt
    have hp := shiftN_perm S hn2 (by omega : t1.val + 1 ≤ S.N) u1.castSucc
    have hle : u1.castSucc.val + (t1.val + 1) ≤ S.N := by simp; omega
    simp only [hle, ↓reduceDIte] at hp
    change S1.perm u1.castSucc ⟨S1.col u1, _⟩ = 0 at hu1_0
    rw [hp] at hu1_0
    simp only [Equiv.trans_apply] at hu1_0
    have hS_t : S.perm ⟨u1.val + (t1.val + 1), by omega⟩ ⟨S1.col u1, by have := S1.hcol u1; omega⟩ = Fin.last m := by
      have := congrArg (S.perm ⟨t1.val + 1, by omega⟩) hu1_0
      rw [Equiv.apply_symm_apply] at this
      exact this.trans hperm1_0
    have hcol_eq : S1.col u1 = S.col ⟨u1.val + (t1.val + 1), hlt⟩ := by
      have hc := shiftN_col S hn2 (by omega : t1.val + 1 ≤ S.N) u1
      simp only [hlt, ↓reduceDIte] at hc; exact hc
    have hleft : S.perm (⟨u1.val + (t1.val + 1), hlt⟩ : Fin S.N).castSucc
        ⟨S.col ⟨u1.val + (t1.val + 1), hlt⟩, by have := S.hcol ⟨u1.val + (t1.val + 1), hlt⟩; omega⟩ = Fin.last m := by
      convert hS_t using 1; exact congrArg _ (Fin.ext hcol_eq.symm)
    exact S.perm_left_ne_last ⟨u1.val + (t1.val + 1), hlt⟩ hleft
  have hu1_lt : u1.val < S.N := lt_of_lt_of_eq u1.isLt hS1_N
  let t0 : Fin S.N := ⟨u1.val + (t1.val + 1) - S.N, by omega⟩
  have hp_u1 : S1.perm u1.castSucc =
      Fin.revPerm.trans ((S.perm t0.castSucc).trans (S.perm t1.succ).symm) := by
    have hp := shiftN_perm S hn2 (by omega : t1.val + 1 ≤ S.N) u1.castSucc
    by_cases heq : u1.castSucc.val + (t1.val + 1) ≤ S.N
    · simp only [heq, ↓reduceDIte] at hp
      have hsum : u1.val + (t1.val + 1) = S.N := by simp at heq; omega
      have hN_eq : (⟨u1.castSucc.val + (t1.val + 1), by omega⟩ : Fin (S.N + 1)) = ⟨S.N, by omega⟩ :=
        Fin.ext (by simp [hsum])
      have ht0_0 : t0.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp [t0]; omega)
      rw [hp, hN_eq, ht0_0, S.hstart, Equiv.refl_trans]
      have hrevN : S.perm ⟨S.N, by omega⟩ = Fin.revPerm := by apply Equiv.ext; intro i; exact S.hend i
      rw [hrevN]; rfl
    · simp only [heq, ↓reduceDIte] at hp
      rw [hp]; rfl
  have hcol_u1 : S1.col u1 = m - 1 - S.col t0 := by
    have hc := shiftN_col S hn2 (by omega : t1.val + 1 ≤ S.N) u1
    have hnot' : ¬ (u1.val + (t1.val + 1) < S.N) := by omega
    simp only [hnot', ↓reduceDIte] at hc; exact hc
  have ht0_lt_t1 : t0.val < t1.val := by
    by_contra hge; push Not at hge
    have ht0_eq : t0 = t1 := Fin.ext (by simp [t0] at hge ⊢; omega)
    change S1.perm u1.castSucc ⟨S1.col u1 + 1, S1.hcol u1⟩ = Fin.last m at hu1_L
    rw [hp_u1] at hu1_L
    simp only [Equiv.trans_apply, Fin.revPerm_apply] at hu1_L
    have hS_t : S.perm t0.castSucc (Fin.rev ⟨S1.col u1 + 1, S1.hcol u1⟩) = q := by
      have := congrArg (S.perm t1.succ) hu1_L
      rw [Equiv.apply_symm_apply] at this
      exact this
    have hrev1 : Fin.rev (⟨S1.col u1 + 1, S1.hcol u1⟩ : Fin (m + 1)) =
        ⟨S.col t0, by have := S.hcol t0; omega⟩ := by
      ext; simp [Fin.rev, hcol_u1]; have := S.hcol t0; omega
    rw [hrev1] at hS_t
    have : S.perm t1.castSucc ⟨0, by omega⟩ = q := by
      convert hS_t using 2
      · exact congrArg (fun x : Fin S.N => S.perm x.castSucc) ht0_eq.symm
      · exact Fin.ext (by simp [ht0_eq, hcol1])
    exact hq_ne_0 (this.symm.trans h0_1)
  -- S1.col u1 must be 0 (not m - 1, else S.col t0 = 0, contradicting t0 < t1 and hcol0_iff)
  have hu1_col0 : S1.col u1 = 0 := by
    rcases hu1_col with h | h
    · exact h
    · exfalso
      have hct0 : S.col t0 = 0 := by have := S.hcol t0; omega
      have := (hcol0_iff t0).mp hct0
      rw [this] at ht0_lt_t1; omega
  have hcol0_t0 : S.col t0 = m - 1 := by have := S.hcol t0; omega
  have hperm_t0_q : S.perm t0.castSucc ⟨m - 1, by omega⟩ = q := by
    change S1.perm u1.castSucc ⟨S1.col u1 + 1, S1.hcol u1⟩ = Fin.last m at hu1_L
    rw [hp_u1] at hu1_L
    simp only [Equiv.trans_apply, Fin.revPerm_apply] at hu1_L
    have := congrArg (S.perm t1.succ) hu1_L
    rw [Equiv.apply_symm_apply] at this
    have hr : Fin.rev (⟨S1.col u1 + 1, S1.hcol u1⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by
      ext; simp [Fin.rev, hu1_col0]
    rwa [hr] at this
  have hperm_t0_L : S.perm t0.castSucc ⟨m, by omega⟩ = Fin.last m := by
    change S1.perm u1.castSucc ⟨S1.col u1, _⟩ = 0 at hu1_0
    rw [hp_u1] at hu1_0
    simp only [Equiv.trans_apply, Fin.revPerm_apply] at hu1_0
    have := congrArg (S.perm t1.succ) hu1_0
    rw [Equiv.apply_symm_apply] at this
    have hr : Fin.rev (⟨S1.col u1, by have := S1.hcol u1; omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := by
      ext; simp [Fin.rev, hu1_col0]
    rw [hr] at this
    exact this.trans hperm1_0
  -- From unique_col_zero on S1, for any t < t1, S.col t = m - 1 ↔ t = t0
  have hS1_col0_iff := (unique_col_zero_of_swap_first_last S1 u1 hu1_col0
    (by convert hu1_0 using 2; ext; simp [hu1_col0])
    (by convert hu1_L using 2; ext; simp [hu1_col0])).2.2
  have hcolm_before_t1 : ∀ t : Fin S.N, t.val < t1.val → (S.col t = m - 1 ↔ t = t0) := by
    intro t ht
    let u : Fin S1.N := ⟨t.val + S.N - (t1.val + 1), by rw [hS1_N]; omega⟩
    have hcu : S1.col u = m - 1 - S.col t := by
      have hc := shiftN_col S hn2 (by omega : t1.val + 1 ≤ S.N) u
      have hnot : ¬ (u.val + (t1.val + 1) < S.N) := by simp [u]; omega
      simp only [hnot, ↓reduceDIte] at hc
      rw [hc]; congr 1; congr 1; ext; simp [u]; omega
    constructor
    · intro hct
      have hu0 : S1.col u = 0 := by omega
      have hu_eq : u = u1 := (hS1_col0_iff u).mp hu0
      have hv := congrArg Fin.val hu_eq
      ext; simp [u, t0] at hv ⊢; omega
    · rintro rfl; exact hcol0_t0
  -- Step 3: Shift by t0.val + 1 to find t2 > t1
  let S2 := S.shiftN hn2 (t0.val + 1)
  have hS2_min : IsMinimal S2 := hmin.shiftN hn2 (t0.val + 1)
  have hS2_N : S2.N = S.N := shiftN_N S hn2 (t0.val + 1)
  have hperm0_0 : S.perm t0.succ ⟨0, by omega⟩ = 0 := by
    have := h0_before1 t0.succ ht0_lt_t1
    have : (⟨0, by omega⟩ : Fin (m + 1)) = S.pos t0.succ 0 := by rw [this]; rfl
    rw [this, pos, Equiv.apply_symm_apply]
  have hperm0_q : S.perm t0.succ (Fin.last m) = q := by
    have hst := (S.hstep t0).2
    rw [hst, Equiv.trans_apply]
    have hswap : Equiv.swap (⟨S.col t0, by have := S.hcol t0; omega⟩ : Fin (m + 1))
        ⟨S.col t0 + 1, S.hcol t0⟩ (Fin.last m) = ⟨m - 1, by omega⟩ := by
      have hlast : Fin.last m = ⟨S.col t0 + 1, S.hcol t0⟩ := by ext; simp [hcol0_t0]; omega
      rw [hlast, Equiv.swap_apply_right]; ext; simp [hcol0_t0]
    rw [hswap]; exact hperm_t0_q
  obtain ⟨u2, hu2_col, hu2_0, hu2_L⟩ := minimal_swap_first_last hm S2 hS2_min
  -- u2 cannot wrap around (else 0 swaps at some step ≤ t0 < t1, contradicting h0_before1!)
  have hu2_nowrap : u2.val + (t0.val + 1) < S.N := by
    by_contra hge; push Not at hge
    have hu2_lt : u2.val < S.N := lt_of_lt_of_eq u2.isLt hS2_N
    let t : Fin S.N := ⟨u2.val + (t0.val + 1) - S.N, by omega⟩
    have ht_le : t.val ≤ t0.val := by simp [t]; omega
    have hp_u2 : S2.perm u2.castSucc =
        Fin.revPerm.trans ((S.perm t.castSucc).trans (S.perm t0.succ).symm) := by
      have hp := shiftN_perm S hn2 (by omega : t0.val + 1 ≤ S.N) u2.castSucc
      by_cases heq : u2.castSucc.val + (t0.val + 1) ≤ S.N
      · simp only [heq, ↓reduceDIte] at hp
        have hsum : u2.val + (t0.val + 1) = S.N := by simp at heq; omega
        have hN_eq : (⟨u2.castSucc.val + (t0.val + 1), by omega⟩ : Fin (S.N + 1)) = ⟨S.N, by omega⟩ :=
          Fin.ext (by simp [hsum])
        have ht_0 : t.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp [t]; omega)
        rw [hp, hN_eq, ht_0, S.hstart, Equiv.refl_trans]
        have hrevN : S.perm ⟨S.N, by omega⟩ = Fin.revPerm := by apply Equiv.ext; intro i; exact S.hend i
        rw [hrevN]; rfl
      · simp only [heq, ↓reduceDIte] at hp
        rw [hp]; rfl
    have hcol_u2 : S2.col u2 = m - 1 - S.col t := by
      have hc := shiftN_col S hn2 (by omega : t0.val + 1 ≤ S.N) u2
      have hnot : ¬ (u2.val + (t0.val + 1) < S.N) := by omega
      simp only [hnot, ↓reduceDIte] at hc; exact hc
    change S2.perm u2.castSucc ⟨S2.col u2, _⟩ = 0 at hu2_0
    rw [hp_u2] at hu2_0
    simp only [Equiv.trans_apply, Fin.revPerm_apply] at hu2_0
    have := congrArg (S.perm t0.succ) hu2_0
    rw [Equiv.apply_symm_apply] at this
    have hrev : Fin.rev (⟨S2.col u2, by have := S2.hcol u2; omega⟩ : Fin (m + 1)) =
        ⟨S.col t + 1, S.hcol t⟩ := by
      ext; simp [Fin.rev, hcol_u2]; have := S.hcol t; omega
    rw [hrev] at this
    exact S.perm_right_ne_zero t (this.trans hperm0_0)
  let t2 : Fin S.N := ⟨u2.val + (t0.val + 1), hu2_nowrap⟩
  have hcol_u2 : S2.col u2 = S.col t2 := by
    have hc := shiftN_col S hn2 (by omega : t0.val + 1 ≤ S.N) u2
    simp only [hu2_nowrap, ↓reduceDIte] at hc; exact hc
  have hp_u2 : S2.perm u2.castSucc = (S.perm t2.castSucc).trans (S.perm t0.succ).symm := by
    have hp := shiftN_perm S hn2 (by omega : t0.val + 1 ≤ S.N) u2.castSucc
    have hle : u2.castSucc.val + (t0.val + 1) ≤ S.N := by simp; omega
    simp only [hle, ↓reduceDIte] at hp; exact hp
  have hperm_t2_0 : S.perm t2.castSucc ⟨S.col t2, by have := S.hcol t2; omega⟩ = 0 := by
    change S2.perm u2.castSucc ⟨S2.col u2, _⟩ = 0 at hu2_0
    rw [hp_u2] at hu2_0; simp only [Equiv.trans_apply] at hu2_0
    have := congrArg (S.perm t0.succ) hu2_0
    rw [Equiv.apply_symm_apply] at this
    have h1 := this.trans hperm0_0
    convert h1 using 2; ext; simp [hcol_u2]
  have hperm_t2_q : S.perm t2.castSucc ⟨S.col t2 + 1, S.hcol t2⟩ = q := by
    change S2.perm u2.castSucc ⟨S2.col u2 + 1, S2.hcol u2⟩ = Fin.last m at hu2_L
    rw [hp_u2] at hu2_L; simp only [Equiv.trans_apply] at hu2_L
    have := congrArg (S.perm t0.succ) hu2_L
    rw [Equiv.apply_symm_apply] at this
    have h1 := this.trans hperm0_q
    convert h1 using 2; ext; simp [hcol_u2]
  -- S2.col u2 must be m - 1 (not 0, else S.col t2 = 0 → t2 = t1 → q = Fin.last m!)
  have hu2_colm : S2.col u2 = m - 1 := by
    rcases hu2_col with h | h
    · exfalso
      have hct2 : S.col t2 = 0 := by omega
      have ht2_eq : t2 = t1 := (hcol0_iff t2).mp hct2
      rw [ht2_eq] at hperm_t2_q
      have : S.perm t1.castSucc ⟨1, by omega⟩ = q := by
        convert hperm_t2_q using 2; ext; simp [hcol1]
      exact hq_ne_L (this.symm.trans hL_1)
    · exact h
  have hcol_t2 : S.col t2 = m - 1 := by omega
  have ht1_lt_t2 : t1.val < t2.val := by
    by_contra hle; push Not at hle
    have hpos0 := h0_before1 t2.castSucc hle
    have hpos_t2 : (S.pos t2.castSucc 0).val = m - 1 := by
      have ⟨h1, _⟩ := (S.pos_zero_step t2).1 hperm_t2_0; omega
    rw [hpos0] at hpos_t2; simp at hpos_t2; omega
  -- From unique_col_last on S2, for any t > t0, S.col t = m - 1 ↔ t = t2
  have hS2_colm_iff := unique_col_last_of_swap_first_last S2 u2 hu2_colm
    (by convert hu2_0 using 2; ext; simp [hu2_colm])
    (by convert hu2_L using 2; ext; simp [hu2_colm]; omega)
  have hcolm_iff : ∀ t : Fin S.N, S.col t = m - 1 ↔ t = t0 ∨ t = t2 := by
    intro t
    by_cases hlt : t.val < t1.val
    · rw [hcolm_before_t1 t hlt]
      constructor
      · exact Or.inl
      · rintro (rfl | rfl)
        · rfl
        · omega
    · have hgt : t0.val < t.val := by omega
      let u : Fin S2.N := ⟨t.val - (t0.val + 1), by rw [hS2_N]; omega⟩
      have hcu : S2.col u = S.col t := by
        have hc := shiftN_col S hn2 (by omega : t0.val + 1 ≤ S.N) u
        have hlt' : u.val + (t0.val + 1) < S.N := by simp [u]; omega
        simp only [hlt', ↓reduceDIte] at hc
        rw [hc]; congr 1; ext; simp [u]; omega
      constructor
      · intro hct
        have hum : S2.col u = m - 1 := by omega
        have hu_eq : u = u2 := (hS2_colm_iff u).mp hum
        have hv := congrArg Fin.val hu_eq
        right; ext; simp [u, t2] at hv ⊢; omega
      · rintro (rfl | rfl)
        · omega
        · exact hcol_t2
  refine ⟨S, hmin, hNle_eq, t0, t1, t2, q, ht0_lt_t1, ht1_lt_t2, hq_ne_0, hq_ne_L,
    hcol0_t0, hperm_t0_q, hperm_t0_L, hcol1, h0_1, hL_1, hcol_t2, ?_, ?_, hcol0_iff, hcolm_iff⟩
  · convert hperm_t2_0 using 2; ext; simp [hcol_t2]
  · convert hperm_t2_q using 2; ext; simp [hcol_t2]; omega

/-! ## Section D: Theorem 2 of Ábrego, Balogh, Fernández-Merchant, Leaños & Salazar (2007) -/

/-- `chIvl` under `rev`: column `c` maps to `n - 2 - c`. -/
private theorem chIvl_rev {n : ℕ} (S : HalfPeriod n) {a b c : ℕ} (hc : c + 1 < n) :
    S.rev.chIvl a b c = S.chIvl a b (n - 2 - c) := by
  unfold chIvl rev
  refine congrArg Finset.card ?_
  ext t
  simp only [mem_filter, mem_univ, true_and]
  have hcol := S.hcol t
  omega

/-- Four-interval version of Proposition 5 obtained by applying `prop5` to `(Λ.shiftN hn s).rev`. -/
private theorem chIvl_four_ivl_prop5 {m : ℕ} (Λ : HalfPeriod m) (hm : 2 ≤ m)
    {s t w : ℕ} (hst : s ≤ t) (htw : t ≤ w) (hwN : w ≤ Λ.N)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ m) :
    3 * k ≤ m + Λ.chIvl 0 s (k - 1) + Λ.chIvl s t (m - 1 - k) +
      Λ.chIvl t w (k - 1) + Λ.chIvl w Λ.N (m - 1 - k) := by
  let Λ1 := Λ.shiftN hm s
  have hN1 : Λ1.N = Λ.N := shiftN_N Λ hm s
  let s1 : Fin (Λ1.rev.N + 1) := ⟨t - s, by change t - s < Λ1.N + 1; omega⟩
  let t1 : Fin (Λ1.rev.N + 1) := ⟨w - s, by change w - s < Λ1.N + 1; omega⟩
  have hst1 : s1 ≤ t1 := by change t - s ≤ w - s; omega
  have hp := prop5 Λ1.rev hst1 hk1 hk2
  have hrev1 : Λ1.rev.chIvl 0 s1.val (k - 1) = Λ1.chIvl 0 (t - s) (m - 1 - k) := by
    have := chIvl_rev Λ1 (a := 0) (b := s1.val) (c := k - 1) (by omega)
    rw [this]; congr 1; omega
  have hrev2 : Λ1.rev.chIvl s1.val t1.val (m - 1 - k) = Λ1.chIvl (t - s) (w - s) (k - 1) := by
    have := chIvl_rev Λ1 (a := s1.val) (b := t1.val) (c := m - 1 - k) (by omega)
    rw [this]; congr 1; omega
  have hrev3 : Λ1.rev.chIvl t1.val Λ1.rev.N (k - 1) = Λ1.chIvl (w - s) Λ1.N (m - 1 - k) := by
    have := chIvl_rev Λ1 (a := t1.val) (b := Λ1.rev.N) (c := k - 1) (by omega)
    rw [this]; congr 1; omega
  rw [hrev1, hrev2, hrev3] at hp
  -- Relate Λ1.chIvl to Λ.chIvl
  have h1 : Λ1.chIvl 0 (t - s) (m - 1 - k) = Λ.chIvl s t (m - 1 - k) := by
    unfold chIvl
    refine Finset.card_bij (fun (u : Fin Λ1.N) hu => (⟨u.val + s, by have := (mem_filter.mp hu).2; omega⟩ : Fin Λ.N))
      ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      have hlt : u.val + s < Λ.N := by omega
      have hc := shiftN_col Λ hm (by omega : s ≤ Λ.N) u
      simp only [hlt, ↓reduceDIte] at hc
      refine ⟨by omega, by omega, by rw [← hc]; exact hu.2.2⟩
    · intro u1 _ u2 _ h
      have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      let u : Fin Λ1.N := ⟨v.val - s, by rw [hN1]; omega⟩
      have hlt : u.val + s < Λ.N := by simp [u]; omega
      have hc := shiftN_col Λ hm (by omega : s ≤ Λ.N) u
      simp only [hlt, ↓reduceDIte] at hc
      refine ⟨u, mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, by simp [u]; omega, ?_⟩, Fin.ext (by simp [u]; omega)⟩
      rw [hc]; convert hv.2.2 using 2; ext; simp [u]; omega
  have h2 : Λ1.chIvl (t - s) (w - s) (k - 1) = Λ.chIvl t w (k - 1) := by
    unfold chIvl
    refine Finset.card_bij (fun (u : Fin Λ1.N) hu => (⟨u.val + s, by have := (mem_filter.mp hu).2; omega⟩ : Fin Λ.N))
      ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      have hlt : u.val + s < Λ.N := by omega
      have hc := shiftN_col Λ hm (by omega : s ≤ Λ.N) u
      simp only [hlt, ↓reduceDIte] at hc
      refine ⟨by omega, by omega, by rw [← hc]; exact hu.2.2⟩
    · intro u1 _ u2 _ h
      have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      let u : Fin Λ1.N := ⟨v.val - s, by rw [hN1]; omega⟩
      have hlt : u.val + s < Λ.N := by simp [u]; omega
      have hc := shiftN_col Λ hm (by omega : s ≤ Λ.N) u
      simp only [hlt, ↓reduceDIte] at hc
      refine ⟨u, mem_filter.mpr ⟨mem_univ _, by simp [u]; omega, by simp [u]; omega, ?_⟩, Fin.ext (by simp [u]; omega)⟩
      rw [hc]; convert hv.2.2 using 2; ext; simp [u]; omega
  have h3 : Λ1.chIvl (w - s) Λ1.N (m - 1 - k) =
      Λ.chIvl w Λ.N (m - 1 - k) + Λ.chIvl 0 s (k - 1) := by
    -- Split [w - s, Λ1.N) at Λ.N - s
    have hsplit : Λ1.chIvl (w - s) Λ1.N (m - 1 - k) =
        Λ1.chIvl (w - s) (Λ.N - s) (m - 1 - k) + Λ1.chIvl (Λ.N - s) Λ1.N (m - 1 - k) := by
      unfold chIvl
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp only [mem_union, mem_filter, mem_univ, true_and]
        have := lt_of_lt_of_eq u.isLt hN1
        constructor
        · intro ⟨h1, h2, h3⟩
          by_cases hlt : u.val < Λ.N - s
          · exact Or.inl ⟨h1, hlt, h3⟩
          · exact Or.inr ⟨by omega, h2, h3⟩
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, by omega, h3⟩
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [mem_filter, mem_univ, true_and] at hu1 hu2; omega
    rw [hsplit]
    congr 1
    · unfold chIvl
      refine Finset.card_bij (fun (u : Fin Λ1.N) hu => (⟨u.val + s, by have := (mem_filter.mp hu).2; omega⟩ : Fin Λ.N))
        ?_ ?_ ?_
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        have hlt : u.val + s < Λ.N := by omega
        have hc := shiftN_col Λ hm (by omega : s ≤ Λ.N) u
        simp only [hlt, ↓reduceDIte] at hc
        refine ⟨by omega, by omega, by rw [← hc]; exact hu.2.2⟩
      · intro u1 _ u2 _ h
        have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        let u : Fin Λ1.N := ⟨v.val - s, by rw [hN1]; omega⟩
        have hlt : u.val + s < Λ.N := by simp [u]; omega
        have hc := shiftN_col Λ hm (by omega : s ≤ Λ.N) u
        simp only [hlt, ↓reduceDIte] at hc
        refine ⟨u, mem_filter.mpr ⟨mem_univ _, by simp [u]; omega, by simp [u]; omega, ?_⟩, Fin.ext (by simp [u]; omega)⟩
        rw [hc]; convert hv.2.2 using 2; ext; simp [u]; omega
    · unfold chIvl
      refine Finset.card_bij (fun (u : Fin Λ1.N) _ => (⟨u.val + s - Λ.N, by have := lt_of_lt_of_eq u.isLt hN1; omega⟩ : Fin Λ.N))
        ?_ ?_ ?_
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        have hnot : ¬ (u.val + s < Λ.N) := by omega
        have hc := shiftN_col Λ hm (by omega : s ≤ Λ.N) u
        simp only [hnot, ↓reduceDIte] at hc
        have hcol_v := Λ.hcol ⟨u.val + s - Λ.N, by have := lt_of_lt_of_eq u.isLt hN1; omega⟩
        have hcol_eq := hu.2.2; rw [hc] at hcol_eq
        refine ⟨Nat.zero_le _, by have := lt_of_lt_of_eq u.isLt hN1; omega, by omega⟩
      · intro u1 hu1 u2 hu2 h
        simp only [mem_filter, mem_univ, true_and] at hu1 hu2
        have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        let u : Fin Λ1.N := ⟨v.val + Λ.N - s, by rw [hN1]; omega⟩
        have hnot : ¬ (u.val + s < Λ.N) := by simp [u]; omega
        have hc := shiftN_col Λ hm (by omega : s ≤ Λ.N) u
        simp only [hnot, ↓reduceDIte] at hc
        have hcol_v : Λ.col ⟨u.val + s - Λ.N, by have := lt_of_lt_of_eq u.isLt hN1; omega⟩ = Λ.col v := by
          congr 1; ext; simp [u]; omega
        refine ⟨u, mem_filter.mpr ⟨mem_univ _, by simp [u]; omega, u.isLt, ?_⟩, Fin.ext (by simp [u]; omega)⟩
        rw [hc, hcol_v, hv.2.2]; omega
  rw [h1, h2, h3] at hp
  omega

/-- Helper: under `delElemPerm q σ`, the position of `predSkip q x hx` is `predSkip (σ.symm q) (σ.symm x)`. -/
private theorem delElemPerm_symm_val {n : ℕ} (q : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1)))
    {x : Fin (n + 1)} (hx : x ≠ q) :
    ((delElemPerm q σ).symm (predSkip q x hx)).val =
      if (σ.symm x).val < (σ.symm q).val then (σ.symm x).val else (σ.symm x).val - 1 := by
  have hne : σ.symm x ≠ σ.symm q := fun h => hx (σ.symm.injective h)
  let p := σ.symm q
  let y : Fin n := predSkip p (σ.symm x) hne
  have happ : delElemPerm q σ y = predSkip q x hx := by
    rw [delElemPerm_apply]
    have hsucc : p.succAbove y = σ.symm x := by
      unfold y predSkip
      split_ifs with hlt
      · rw [Fin.succAbove_of_castSucc_lt]; ext; simp
        change (σ.symm x).val < p.val; exact hlt
      · rw [Fin.succAbove_of_le_castSucc]; ext; simp; omega
        change p.val ≤ (σ.symm x).val - 1
        have : (σ.symm x).val ≠ p.val := fun heq => hne (Fin.ext heq)
        omega
    exact predSkip_congr (by rw [hsucc, Equiv.apply_symm_apply])
  have hsymm : (delElemPerm q σ).symm (predSkip q x hx) = y := by
    rw [Equiv.symm_apply_eq]; exact happ.symm
  rw [hsymm]
  unfold y predSkip
  split_ifs <;> rfl

/-- Helper: deleting an element preserves the strict position-vs-column inequalities for any other element. -/
private theorem deleteElem_pos_cmp {n : ℕ} (S : HalfPeriod (n + 1)) (q : Fin (n + 1))
    {S' : HalfPeriod n} {emb : Fin S'.N ↪o Fin S.N}
    (hcol_eq : ∀ u : Fin S'.N, S'.col u =
      if S.col (emb u) + 1 < (S.pos (emb u).castSucc q).val then S.col (emb u) else S.col (emb u) - 1)
    (hdichot : ∀ u : Fin S'.N,
      S.col (emb u) + 1 < (S.pos (emb u).castSucc q).val ∨ (S.pos (emb u).castSucc q).val < S.col (emb u))
    (hperm : ∀ u : Fin S'.N, S'.perm u.castSucc = delElemPerm q (S.perm (emb u).castSucc))
    (u : Fin S'.N) {x : Fin (n + 1)} (hx : x ≠ q) :
    (S'.col u + 1 < (S'.pos u.castSucc (predSkip q x hx)).val ↔
      S.col (emb u) + 1 < (S.pos (emb u).castSucc x).val) ∧
    ((S'.pos u.castSucc (predSkip q x hx)).val < S'.col u ↔
      (S.pos (emb u).castSucc x).val < S.col (emb u)) := by
  have hpos' : (S'.pos u.castSucc (predSkip q x hx)).val =
      if (S.pos (emb u).castSucc x).val < (S.pos (emb u).castSucc q).val
      then (S.pos (emb u).castSucc x).val
      else (S.pos (emb u).castSucc x).val - 1 := by
    unfold pos; rw [hperm u]; exact delElemPerm_symm_val q (S.perm (emb u).castSucc) hx
  have hne_pos : (S.pos (emb u).castSucc x).val ≠ (S.pos (emb u).castSucc q).val := by
    intro h; exact hx ((S.perm (emb u).castSucc).symm.injective (Fin.ext h))
  rw [hpos', hcol_eq u]
  rcases hdichot u with hgt | hlt
  · simp only [hgt, ↓reduceIte]
    split_ifs <;> omega
  · have hnot : ¬ (S.col (emb u) + 1 < (S.pos (emb u).castSucc q).val) := by omega
    simp only [hnot, ↓reduceIte]
    split_ifs <;> omega

/-- Shifting the minimal half-period from Lemma 4 by `t0 + 1` puts the three extreme elements at
`0`, `Fin.last m`, and `⟨m - 1, _⟩` with clean trajectories separated by `t1' < t2'`. -/
private theorem shifted_three_extreme {m : ℕ} (hm : 3 ≤ m) (S0 : HalfPeriod (m + 1)) :
    ∃ (S' : HalfPeriod (m + 1)) (t1' t2' : Fin S'.N),
      (∀ k, 2 * k + 2 < m + 1 → S'.Nle k ≤ S0.Nle k) ∧
      t1'.val < t2'.val ∧
      (∀ u : Fin (S'.N + 1), u ≤ t1'.castSucc → S'.pos u 0 = 0) ∧
      S'.pos t1'.succ 0 = ⟨1, by omega⟩ ∧
      S'.pos t2'.castSucc 0 = ⟨m - 1, by omega⟩ ∧
      (∀ u : Fin (S'.N + 1), t2'.succ ≤ u → S'.pos u 0 = Fin.last m) ∧
      (∀ u : Fin (S'.N + 1), u ≤ t2'.castSucc → S'.pos u (Fin.last m) = Fin.last m) ∧
      S'.pos t2'.succ (Fin.last m) = ⟨m - 1, by omega⟩ ∧
      S'.pos t1'.castSucc ⟨m - 1, by omega⟩ = ⟨1, by omega⟩ ∧
      (∀ u1 u2 : Fin (S'.N + 1), u1 ≤ u2 → u2 ≤ t1'.succ →
        S'.pos u2 ⟨m - 1, by omega⟩ ≤ S'.pos u1 ⟨m - 1, by omega⟩) ∧
      (∀ u : Fin (S'.N + 1), t1'.succ ≤ u → u.val < S'.N →
        S'.pos u ⟨m - 1, by omega⟩ = 0) := by
  obtain ⟨S_min, hle0, hmin0⟩ := exists_minimal_le S0
  obtain ⟨S, _, hNle_S, t0, t1, t2, q, ht01, ht12, _, _, hcol0, hperm0_q, hperm0_L,
    hcol1, hperm1_0, hperm1_L, hcol2, hperm2_0, hperm2_q, _, _⟩ := minimal_three_extreme hm S_min hmin0
  obtain ⟨h0_before1, hL_after1, _⟩ := unique_col_zero_of_swap_first_last S t1 hcol1 hperm1_0 hperm1_L
  have hn2 : 2 ≤ m + 1 := by omega
  let S' := S.shiftN hn2 (t0.val + 1)
  have hN' : S'.N = S.N := shiftN_N S hn2 (t0.val + 1)
  have hNle' : ∀ k, 2 * k + 2 < m + 1 → S'.Nle k ≤ S0.Nle k := by
    intro k hk
    rw [Nle_shiftN S hn2 (t0.val + 1) hk, hNle_S k hk]
    exact hle0 k hk
  -- Key permutation values at t0.succ in S
  have hS_t0succ_0 : S.perm t0.succ 0 = 0 := by
    have h := h0_before1 t0.succ ht01
    exact ((Equiv.symm_apply_eq _).mp h).symm
  have hS_t0succ_q : S.perm t0.succ (Fin.last m) = q := by
    have hst := (S.hstep t0).2
    rw [hst, Equiv.trans_apply]
    have hlast : Fin.last m = ⟨S.col t0 + 1, S.hcol t0⟩ := by ext; simp [hcol0]; omega
    have hsw : Equiv.swap (⟨S.col t0, by have := S.hcol t0; omega⟩ : Fin (m + 1))
        ⟨S.col t0 + 1, S.hcol t0⟩ (Fin.last m) = ⟨m - 1, by omega⟩ := by
      rw [hlast, Equiv.swap_apply_right]; ext; simp [hcol0]
    rw [hsw]; exact hperm0_q
  have hS_t0succ_L : S.perm t0.succ ⟨m - 1, by omega⟩ = Fin.last m := by
    have hst := (S.hstep t0).2
    rw [hst, Equiv.trans_apply]
    have hleft : (⟨m - 1, by omega⟩ : Fin (m + 1)) = ⟨S.col t0, by have := S.hcol t0; omega⟩ := by
      ext; simp [hcol0]
    have hsw : Equiv.swap (⟨S.col t0, by have := S.hcol t0; omega⟩ : Fin (m + 1))
        ⟨S.col t0 + 1, S.hcol t0⟩ ⟨m - 1, by omega⟩ = ⟨m, by omega⟩ := by
      rw [hleft, Equiv.swap_apply_left]; ext; simp [hcol0]; omega
    rw [hsw]; exact hperm0_L
  -- Helper for S'.pos u x when u + (t0 + 1) ≤ S.N
  have hpos_nowrap : ∀ (u : Fin (S'.N + 1)) (hle : u.val + (t0.val + 1) ≤ S.N) (x : Fin (m + 1)),
      S'.pos u x = S.pos ⟨u.val + (t0.val + 1), by omega⟩ (S.perm t0.succ x) := by
    intro u hle x
    have hp := shiftN_perm S hn2 (by omega : t0.val + 1 ≤ S.N) u
    simp only [hle, ↓reduceDIte] at hp
    unfold pos
    rw [hp, Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_apply]
    rfl
  -- Helper for S'.pos u x when u + (t0 + 1) > S.N
  have hpos_wrap : ∀ (u : Fin (S'.N + 1)) (hgt : ¬ (u.val + (t0.val + 1) ≤ S.N)) (x : Fin (m + 1)),
      S'.pos u x = Fin.rev (S.pos ⟨u.val + (t0.val + 1) - S.N, by have := lt_of_lt_of_eq u.isLt (congrArg (· + 1) hN'); omega⟩
        (S.perm t0.succ x)) := by
    intro u hgt x
    have hp := shiftN_perm S hn2 (by omega : t0.val + 1 ≤ S.N) u
    simp only [hgt, ↓reduceDIte] at hp
    unfold pos
    rw [hp, Equiv.symm_trans, Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_apply, Equiv.trans_apply]
    rfl
  let t1' : Fin S'.N := ⟨t1.val - (t0.val + 1), by rw [hN']; omega⟩
  let t2' : Fin S'.N := ⟨t2.val - (t0.val + 1), by rw [hN']; omega⟩
  have ht12' : t1'.val < t2'.val := by simp [t1', t2']; omega
  -- S.pos u (Fin.last m) = Fin.last m for u ≤ t0.castSucc
  have hL_before0 : ∀ u : Fin (S.N + 1), u ≤ t0.castSucc → S.pos u (Fin.last m) = Fin.last m := by
    intro u hu
    have hge := S.pos_last_anti hu
    have hpos_t0 : S.pos t0.castSucc (Fin.last m) = Fin.last m := by
      unfold pos; rw [Equiv.symm_apply_eq]; exact hperm0_L.symm
    rw [hpos_t0] at hge
    ext; have := (S.pos u (Fin.last m)).isLt; simp at hge ⊢; omega
  -- S'.pos t1'.castSucc 0 = 0
  have h0_t1' : S'.pos t1'.castSucc 0 = 0 := by
    rw [hpos_nowrap t1'.castSucc (by simp [t1']; omega), hS_t0succ_0]
    have heq : (⟨t1'.castSucc.val + (t0.val + 1), by simp [t1']; omega⟩ : Fin (S.N + 1)) = t1.castSucc :=
      Fin.ext (by simp [t1']; omega)
    rw [heq]; exact h0_before1 t1.castSucc le_rfl
  have h0_before : ∀ u : Fin (S'.N + 1), u ≤ t1'.castSucc → S'.pos u 0 = 0 := by
    intro u hu
    have hle := S'.pos_zero_mono hu
    rw [h0_t1'] at hle; ext; simp at hle ⊢; omega
  have h0_t1'_succ : S'.pos t1'.succ 0 = ⟨1, by omega⟩ := by
    rw [hpos_nowrap t1'.succ (by simp [t1']; omega), hS_t0succ_0]
    have heq : (⟨t1'.succ.val + (t0.val + 1), by simp [t1']; omega⟩ : Fin (S.N + 1)) = t1.succ :=
      Fin.ext (by simp [t1']; omega)
    rw [heq]
    have h0' : S.perm t1.castSucc ⟨S.col t1, by have := S.hcol t1; omega⟩ = 0 := by
      convert hperm1_0 using 2; ext; simp [hcol1]
    have ⟨_, h2⟩ := (S.pos_zero_step t1).1 h0'
    ext; simp [h2, hcol1]
  have h0_t2'_cast : S'.pos t2'.castSucc 0 = ⟨m - 1, by omega⟩ := by
    rw [hpos_nowrap t2'.castSucc (by simp [t2']; omega), hS_t0succ_0]
    have heq : (⟨t2'.castSucc.val + (t0.val + 1), by simp [t2']; omega⟩ : Fin (S.N + 1)) = t2.castSucc :=
      Fin.ext (by simp [t2']; omega)
    rw [heq]
    unfold pos; rw [Equiv.symm_apply_eq]; exact hperm2_0.symm
  have h0_t2'_succ : S'.pos t2'.succ 0 = Fin.last m := by
    rw [hpos_nowrap t2'.succ (by simp [t2']; omega), hS_t0succ_0]
    have heq : (⟨t2'.succ.val + (t0.val + 1), by simp [t2']; omega⟩ : Fin (S.N + 1)) = t2.succ :=
      Fin.ext (by simp [t2']; omega)
    rw [heq]
    have h0' : S.perm t2.castSucc ⟨S.col t2, by have := S.hcol t2; omega⟩ = 0 := by
      convert hperm2_0 using 2; ext; simp [hcol2]
    have ⟨_, h2⟩ := (S.pos_zero_step t2).1 h0'
    ext; simp [h2, hcol2]; omega
  have h0_after : ∀ u : Fin (S'.N + 1), t2'.succ ≤ u → S'.pos u 0 = Fin.last m := by
    intro u hu
    have hge := S'.pos_zero_mono hu
    rw [h0_t2'_succ] at hge
    ext; have := (S'.pos u 0).isLt; simp at hge ⊢; omega
  -- Positions of q' = Fin.last m
  have hq_t2'_cast : S'.pos t2'.castSucc (Fin.last m) = Fin.last m := by
    rw [hpos_nowrap t2'.castSucc (by simp [t2']; omega), hS_t0succ_q]
    have heq : (⟨t2'.castSucc.val + (t0.val + 1), by simp [t2']; omega⟩ : Fin (S.N + 1)) = t2.castSucc :=
      Fin.ext (by simp [t2']; omega)
    rw [heq]
    unfold pos; rw [Equiv.symm_apply_eq]; exact hperm2_q.symm
  have hq_before : ∀ u : Fin (S'.N + 1), u ≤ t2'.castSucc → S'.pos u (Fin.last m) = Fin.last m := by
    intro u hu
    have hge := S'.pos_last_anti hu
    rw [hq_t2'_cast] at hge
    ext; have := (S'.pos u (Fin.last m)).isLt; simp at hge ⊢; omega
  have hq_t2'_succ : S'.pos t2'.succ (Fin.last m) = ⟨m - 1, by omega⟩ := by
    have hcol2' : S'.col t2' = m - 1 := by
      have hc := shiftN_col S hn2 (by omega : t0.val + 1 ≤ S.N) t2'
      have hlt : t2'.val + (t0.val + 1) < S.N := by simp [t2']; omega
      simp only [hlt, ↓reduceDIte] at hc
      rw [hc]; convert hcol2 using 2; ext; simp [t2']; omega
    have hL' : S'.perm t2'.castSucc ⟨S'.col t2' + 1, S'.hcol t2'⟩ = Fin.last m := by
      have : (⟨S'.col t2' + 1, S'.hcol t2'⟩ : Fin (m + 1)) = S'.pos t2'.castSucc (Fin.last m) := by
        rw [hq_t2'_cast]; ext; simp [hcol2']; omega
      rw [this, pos, Equiv.apply_symm_apply]
    have ⟨_, h2⟩ := (S'.pos_last_step t2').1 hL'
    ext; simp [h2, hcol2']
  -- Positions of r' = ⟨m - 1, by omega⟩
  have hr_t1'_cast : S'.pos t1'.castSucc ⟨m - 1, by omega⟩ = ⟨1, by omega⟩ := by
    rw [hpos_nowrap t1'.castSucc (by simp [t1']; omega), hS_t0succ_L]
    have heq : (⟨t1'.castSucc.val + (t0.val + 1), by simp [t1']; omega⟩ : Fin (S.N + 1)) = t1.castSucc :=
      Fin.ext (by simp [t1']; omega)
    rw [heq]
    unfold pos; rw [Equiv.symm_apply_eq]; exact hperm1_L.symm
  have hr_anti : ∀ u1 u2 : Fin (S'.N + 1), u1 ≤ u2 → u2 ≤ t1'.succ →
      S'.pos u2 ⟨m - 1, by omega⟩ ≤ S'.pos u1 ⟨m - 1, by omega⟩ := by
    intro u1 u2 h12 h2t
    have hle1 : u1.val + (t0.val + 1) ≤ S.N := by
      have : u1.val ≤ t1'.succ.val := le_trans h12 h2t
      simp [t1'] at this; omega
    have hle2 : u2.val + (t0.val + 1) ≤ S.N := by
      have : u2.val ≤ t1'.succ.val := h2t
      simp [t1'] at this; omega
    rw [hpos_nowrap u1 hle1, hpos_nowrap u2 hle2, hS_t0succ_L]
    exact S.pos_last_anti (show (⟨u1.val + (t0.val + 1), by omega⟩ : Fin (S.N + 1)) ≤
      ⟨u2.val + (t0.val + 1), by omega⟩ by change u1.val + (t0.val + 1) ≤ u2.val + (t0.val + 1); exact Nat.add_le_add_right h12 _)
  have hr_after : ∀ u : Fin (S'.N + 1), t1'.succ ≤ u → u.val < S'.N →
      S'.pos u ⟨m - 1, by omega⟩ = 0 := by
    intro u hu huN
    by_cases hle : u.val + (t0.val + 1) ≤ S.N
    · rw [hpos_nowrap u hle, hS_t0succ_L]
      apply hL_after1
      change t1.val + 1 ≤ u.val + (t0.val + 1)
      have : t1'.succ.val ≤ u.val := hu
      simp [t1'] at this; omega
    · rw [hpos_wrap u hle, hS_t0succ_L]
      have hle0 : (⟨u.val + (t0.val + 1) - S.N, by have := lt_of_lt_of_eq u.isLt (congrArg (· + 1) hN'); omega⟩ : Fin (S.N + 1)) ≤ t0.castSucc := by
        change u.val + (t0.val + 1) - S.N ≤ t0.val
        omega
      rw [hL_before0 _ hle0]; ext; simp [Fin.rev]
  exact ⟨S', t1', t2', hNle', ht12', h0_before, h0_t1'_succ, h0_t2'_cast, h0_after,
    hq_before, hq_t2'_succ, hr_t1'_cast, hr_anti, hr_after⟩

/-- Helper: for an order embedding `emb : Fin M ↪o Fin N` and threshold `a : ℕ`,
`u.val < (univ.filter (fun v => (emb v).val < a)).card ↔ (emb u).val < a`. -/
private theorem orderEmb_lt_card_iff {M N : ℕ} (emb : Fin M ↪o Fin N) (a : ℕ) (u : Fin M) :
    u.val < (Finset.univ.filter (fun v : Fin M => (emb v).val < a)).card ↔ (emb u).val < a := by
  let F := Finset.univ.filter (fun v : Fin M => (emb v).val < a)
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    have hsub : F ⊆ Finset.univ.filter (fun v : Fin M => v.val < u.val) := by
      intro v hv
      simp only [F, mem_filter, mem_univ, true_and] at hv ⊢
      by_contra huv; push Not at huv
      have hmono := emb.monotone (show u ≤ v from huv)
      have : (emb u).val ≤ (emb v).val := hmono
      omega
    have hcard := Finset.card_le_card hsub
    have hu_card : (Finset.univ.filter (fun v : Fin M => v.val < u.val)).card = u.val := by
      have : (Finset.univ.filter (fun v : Fin M => v.val < u.val)).card = (range u.val).card := by
        refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
        · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv; exact mem_range.mpr hv
        · intro v1 _ v2 _ h; exact Fin.ext h
        · intro i hi; rw [mem_range] at hi
          exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
      rw [this, Finset.card_range]
    dsimp only [F] at hcard; omega
  · intro hlt
    have hsub : Finset.univ.filter (fun v : Fin M => v.val ≤ u.val) ⊆ F := by
      intro v hv
      simp only [F, mem_filter, mem_univ, true_and] at hv ⊢
      have hmono := emb.monotone (show v ≤ u from hv)
      have : (emb v).val ≤ (emb u).val := hmono
      omega
    have hcard := Finset.card_le_card hsub
    have hu_card : (Finset.univ.filter (fun v : Fin M => v.val ≤ u.val)).card = u.val + 1 := by
      have : (Finset.univ.filter (fun v : Fin M => v.val ≤ u.val)).card = (range (u.val + 1)).card := by
        refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
        · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv; rw [mem_range]; omega
        · intro v1 _ v2 _ h; exact Fin.ext h
        · intro i hi; rw [mem_range] at hi
          exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp; omega⟩, rfl⟩
      rw [this, Finset.card_range]
    dsimp only [F] at hcard; omega

/-- Deleting the three distinct elements `0`, `Fin.last (m2 + 2)`, and `⟨m2 + 1, _⟩` from
`S : HalfPeriod (m2 + 3)` produces `Λ : HalfPeriod m2` and an order embedding `emb : Fin Λ.N ↪o Fin S.N`
skipping all swaps involving those three elements and shifting columns by the number of deleted
elements strictly to the left. -/
private theorem delete_three_elems {m2 : ℕ} (S : HalfPeriod (m2 + 3)) :
    ∃ (Λ : HalfPeriod m2) (emb : Fin Λ.N ↪o Fin S.N),
      (∀ u : Fin Λ.N,
        let t := emb u
        let a := S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩
        let b := S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩
        a ≠ 0 ∧ b ≠ 0 ∧ a ≠ Fin.last (m2 + 2) ∧ b ≠ Fin.last (m2 + 2) ∧
        a ≠ ⟨m2 + 1, by omega⟩ ∧ b ≠ ⟨m2 + 1, by omega⟩) ∧
      (∀ u : Fin Λ.N,
        let t := emb u
        (S.col t + 1 < (S.pos t.castSucc 0).val ∨ (S.pos t.castSucc 0).val < S.col t) ∧
        (S.col t + 1 < (S.pos t.castSucc (Fin.last (m2 + 2))).val ∨ (S.pos t.castSucc (Fin.last (m2 + 2))).val < S.col t) ∧
        (S.col t + 1 < (S.pos t.castSucc ⟨m2 + 1, by omega⟩).val ∨ (S.pos t.castSucc ⟨m2 + 1, by omega⟩).val < S.col t) ∧
        Λ.col u = S.col t
          - (if (S.pos t.castSucc 0).val < S.col t then 1 else 0)
          - (if (S.pos t.castSucc (Fin.last (m2 + 2))).val < S.col t then 1 else 0)
          - (if (S.pos t.castSucc ⟨m2 + 1, by omega⟩).val < S.col t then 1 else 0)) := by
  obtain ⟨S1, emb1, hmem1, hcol1, hdich1, hcut1⟩ := S.deleteElem (0 : Fin (m2 + 3))
  have hperm1 : ∀ u : Fin S1.N, S1.perm u.castSucc = delElemPerm 0 (S.perm (emb1 u).castSucc) := by
    intro u
    refine hcut1 (emb1 u).castSucc u.castSucc ?_
    intro v
    simp only [Fin.val_castSucc]
    constructor
    · intro hlt; exact emb1.strictMono hlt
    · intro hlt
      by_contra hge; push Not at hge
      have : (emb1 u).val ≤ (emb1 v).val := emb1.monotone hge
      omega
  have hLm_ne0 : (Fin.last (m2 + 2) : Fin (m2 + 3)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hrm_ne0 : (⟨m2 + 1, by omega⟩ : Fin (m2 + 3)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  let q1 : Fin (m2 + 2) := predSkip 0 (Fin.last (m2 + 2)) hLm_ne0
  let r1 : Fin (m2 + 2) := predSkip 0 ⟨m2 + 1, by omega⟩ hrm_ne0
  have hr1_neq1 : r1 ≠ q1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [r1, q1, predSkip, Fin.val_zero, Fin.val_last] at hv
    split_ifs at hv <;> simp at hv
  obtain ⟨S2, emb2, hmem2, hcol2, hdich2, hcut2⟩ := S1.deleteElem q1
  have hperm2 : ∀ u : Fin S2.N, S2.perm u.castSucc = delElemPerm q1 (S1.perm (emb2 u).castSucc) := by
    intro u
    refine hcut2 (emb2 u).castSucc u.castSucc ?_
    intro v
    simp only [Fin.val_castSucc]
    constructor
    · intro hlt; exact emb2.strictMono hlt
    · intro hlt
      by_contra hge; push Not at hge
      have : (emb2 u).val ≤ (emb2 v).val := emb2.monotone hge
      omega
  let r2 : Fin (m2 + 1) := predSkip q1 r1 hr1_neq1
  obtain ⟨Λ, emb3, _, hcol3, hdich3, _⟩ := S2.deleteElem r2
  let emb : Fin Λ.N ↪o Fin S.N := (emb3.trans emb2).trans emb1
  refine ⟨Λ, emb, ?_, ?_⟩
  · intro u
    have h1 := (hmem1 (emb1 (emb2 (emb3 u)))).mp ⟨emb2 (emb3 u), rfl⟩
    have hd2 := hdich2 (emb3 u)
    have hd3 := hdich3 u
    have hcmp1_q := deleteElem_pos_cmp S 0 hcol1 hdich1 hperm1 (emb2 (emb3 u)) hLm_ne0
    have hcmp1_r := deleteElem_pos_cmp S 0 hcol1 hdich1 hperm1 (emb2 (emb3 u)) hrm_ne0
    have hcmp2_r := deleteElem_pos_cmp S1 q1 hcol2 hdich2 hperm2 (emb3 u) hr1_neq1
    have hqd : S.col (emb u) + 1 < (S.pos (emb u).castSucc (Fin.last (m2 + 2))).val ∨
        (S.pos (emb u).castSucc (Fin.last (m2 + 2))).val < S.col (emb u) := by
      rcases hd2 with h | h
      · exact Or.inl (hcmp1_q.1.mp h)
      · exact Or.inr (hcmp1_q.2.mp h)
    have hrd : S.col (emb u) + 1 < (S.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val ∨
        (S.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val < S.col (emb u) := by
      rcases hd3 with h | h
      · exact Or.inl (hcmp1_r.1.mp (hcmp2_r.1.mp h))
      · exact Or.inr (hcmp1_r.2.mp (hcmp2_r.2.mp h))
    refine ⟨h1.1, h1.2, ?_, ?_, ?_, ?_⟩
    · intro heq
      have hp : (S.pos (emb u).castSucc (Fin.last (m2 + 2))).val = S.col (emb u) := by
        unfold pos; rw [← heq, Equiv.symm_apply_apply]
      omega
    · intro heq
      have hp : (S.pos (emb u).castSucc (Fin.last (m2 + 2))).val = S.col (emb u) + 1 := by
        unfold pos; rw [← heq, Equiv.symm_apply_apply]
      omega
    · intro heq
      have hp : (S.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val = S.col (emb u) := by
        unfold pos; rw [← heq, Equiv.symm_apply_apply]
      omega
    · intro heq
      have hp : (S.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val = S.col (emb u) + 1 := by
        unfold pos; rw [← heq, Equiv.symm_apply_apply]
      omega
  · intro u
    have hd1 := hdich1 (emb2 (emb3 u))
    have hd2 := hdich2 (emb3 u)
    have hd3 := hdich3 u
    have hcmp1_q := deleteElem_pos_cmp S 0 hcol1 hdich1 hperm1 (emb2 (emb3 u)) hLm_ne0
    have hcmp1_r := deleteElem_pos_cmp S 0 hcol1 hdich1 hperm1 (emb2 (emb3 u)) hrm_ne0
    have hcmp2_r := deleteElem_pos_cmp S1 q1 hcol2 hdich2 hperm2 (emb3 u) hr1_neq1
    have hqd : S.col (emb u) + 1 < (S.pos (emb u).castSucc (Fin.last (m2 + 2))).val ∨
        (S.pos (emb u).castSucc (Fin.last (m2 + 2))).val < S.col (emb u) := by
      rcases hd2 with h | h
      · exact Or.inl (hcmp1_q.1.mp h)
      · exact Or.inr (hcmp1_q.2.mp h)
    have hrd : S.col (emb u) + 1 < (S.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val ∨
        (S.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val < S.col (emb u) := by
      rcases hd3 with h | h
      · exact Or.inl (hcmp1_r.1.mp (hcmp2_r.1.mp h))
      · exact Or.inr (hcmp1_r.2.mp (hcmp2_r.2.mp h))
    refine ⟨hd1, hqd, hrd, ?_⟩
    have hq_iff : S1.col (emb2 (emb3 u)) + 1 < (S1.pos (emb2 (emb3 u)).castSucc q1).val ↔
        S.col (emb u) + 1 < (S.pos (emb u).castSucc (Fin.last (m2 + 2))).val := hcmp1_q.1
    have hr_iff : S2.col (emb3 u) + 1 < (S2.pos (emb3 u).castSucc r2).val ↔
        S.col (emb u) + 1 < (S.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val :=
      hcmp2_r.1.trans hcmp1_r.1
    have hemb : emb u = emb1 (emb2 (emb3 u)) := rfl
    rw [hcol3 u]; simp only [hr_iff]
    rw [hcol2 (emb3 u)]; simp only [hq_iff]
    rw [hcol1 (emb2 (emb3 u))]
    simp only [← hemb] at hd1 ⊢
    split_ifs <;> omega

/-- Helper: step-up bound for any element `x` in a `HalfPeriod`. -/
private theorem pos_step_up {n : ℕ} (S : HalfPeriod n) (x : Fin n) (u : Fin S.N) :
    (S.pos u.succ x).val ≤ (S.pos u.castSucc x).val + 1 := by
  rw [S.pos_step u]
  let c : Fin n := ⟨S.col u, by have := S.hcol u; omega⟩
  let c1 : Fin n := ⟨S.col u + 1, S.hcol u⟩
  by_cases h1 : S.pos u.castSucc x = c
  · rw [h1, Equiv.swap_apply_left]
  · by_cases h2 : S.pos u.castSucc x = c1
    · rw [h2, Equiv.swap_apply_right]; simp [c1]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; omega

/-- Helper: step-down bound for any element `x` in a `HalfPeriod`. -/
private theorem pos_step_down {n : ℕ} (S : HalfPeriod n) (x : Fin n) (u : Fin S.N) :
    (S.pos u.castSucc x).val ≤ (S.pos u.succ x).val + 1 := by
  rw [S.pos_step u]
  let c : Fin n := ⟨S.col u, by have := S.hcol u; omega⟩
  let c1 : Fin n := ⟨S.col u + 1, S.hcol u⟩
  by_cases h1 : S.pos u.castSucc x = c
  · rw [h1, Equiv.swap_apply_left]; simp [c]; omega
  · by_cases h2 : S.pos u.castSucc x = c1
    · rw [h2, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; omega

/-- Helper: if `x` moves from `r` to `r + 1` at step `u`, then `S.col u = r` and `x` is on the left. -/
private theorem move_right_of_pos_step {n : ℕ} (S : HalfPeriod n) {x : Fin n} {u : Fin S.N} {r : ℕ}
    (h1 : (S.pos u.castSucc x).val = r) (h2 : (S.pos u.succ x).val = r + 1) :
    S.col u = r ∧ S.perm u.castSucc ⟨S.col u, by have := S.hcol u; omega⟩ = x := by
  have hst' := congrArg Fin.val (S.pos_step u x)
  let c : Fin n := ⟨S.col u, by have := S.hcol u; omega⟩
  let c1 : Fin n := ⟨S.col u + 1, S.hcol u⟩
  by_cases heq1 : S.pos u.castSucc x = c
  · have hcol : S.col u = r := by have := congrArg Fin.val heq1; simp [c, h1] at this; omega
    refine ⟨hcol, ?_⟩
    have : (⟨S.col u, by have := S.hcol u; omega⟩ : Fin n) = S.pos u.castSucc x := heq1.symm
    rw [this, pos, Equiv.apply_symm_apply]
  · by_cases heq2 : S.pos u.castSucc x = c1
    · rw [heq2, Equiv.swap_apply_right] at hst'
      have := congrArg Fin.val heq2; dsimp [c, c1] at hst' this; omega
    · rw [Equiv.swap_apply_of_ne_of_ne heq1 heq2] at hst'; omega

/-- Helper: if `x` moves from `r + 1` to `r` at step `u`, then `S.col u = r` and `x` is on the right. -/
private theorem move_left_of_pos_step {n : ℕ} (S : HalfPeriod n) {x : Fin n} {u : Fin S.N} {r : ℕ}
    (h1 : (S.pos u.castSucc x).val = r + 1) (h2 : (S.pos u.succ x).val = r) :
    S.col u = r ∧ S.perm u.castSucc ⟨S.col u + 1, S.hcol u⟩ = x := by
  have hst' := congrArg Fin.val (S.pos_step u x)
  let c : Fin n := ⟨S.col u, by have := S.hcol u; omega⟩
  let c1 : Fin n := ⟨S.col u + 1, S.hcol u⟩
  by_cases heq1 : S.pos u.castSucc x = c
  · rw [heq1, Equiv.swap_apply_left] at hst'
    have := congrArg Fin.val heq1; dsimp [c, c1] at hst' this; omega
  · by_cases heq2 : S.pos u.castSucc x = c1
    · have hcol : S.col u = r := by have := congrArg Fin.val heq2; simp [c1, h1] at this; omega
      refine ⟨hcol, ?_⟩
      have : (⟨S.col u + 1, S.hcol u⟩ : Fin n) = S.pos u.castSucc x := heq2.symm
      rw [this, pos, Equiv.apply_symm_apply]
    · rw [Equiv.swap_apply_of_ne_of_ne heq1 heq2] at hst'; omega

/-- Arithmetic recurrence for the ABFLS Theorem 2 `(≤ k)`-edge lower bound. -/
private theorem E_thm2_rec {n k : ℕ} (hk1 : 1 ≤ k) (hn : 2 * k + 2 < n) :
    3 * (k + 2).choose 2 + ∑ j ∈ range (k + 1), (3 * j + 3 - n) =
      (6 * k + 3) +
      (if k = 1 then 0 else 3 * k.choose 2 + ∑ j ∈ range (k - 1), (3 * j + 3 - (n - 3))) +
      (3 * k + 3 - n) := by
  have hch : 3 * (k + 2).choose 2 = 3 * k.choose 2 + (6 * k + 3) := by
    have h1 : (k + 2).choose 2 = k.choose 2 + 2 * k + 1 := by
      simp [Nat.choose_succ_succ]; omega
    omega
  rw [Finset.sum_range_succ]
  split_ifs with hk
  · subst hk
    norm_num
    omega
  · have hsum : ∑ j ∈ range k, (3 * j + 3 - n) = ∑ j ∈ range (k - 1), (3 * j + 3 - (n - 3)) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      rw [Finset.sum_range_succ']
      have h0 : 3 * 0 + 3 - n = 0 := by omega
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      omega
    rw [hsum, hch]
    omega

private theorem ne_of_perm_left {n : ℕ} {S : HalfPeriod n} {t1 t2 : Fin S.N} {x : Fin n}
    (h1 : S.perm t1.castSucc ⟨S.col t1, by have := S.hcol t1; omega⟩ ≠ x)
    (h2 : S.perm t2.castSucc ⟨S.col t2, by have := S.hcol t2; omega⟩ = x) : t1 ≠ t2 :=
  fun h => h1 (h ▸ h2)

private theorem ne_of_perm_right {n : ℕ} {S : HalfPeriod n} {t1 t2 : Fin S.N} {x : Fin n}
    (h1 : S.perm t1.castSucc ⟨S.col t1 + 1, S.hcol t1⟩ ≠ x)
    (h2 : S.perm t2.castSucc ⟨S.col t2 + 1, S.hcol t2⟩ = x) : t1 ≠ t2 :=
  fun h => h1 (h ▸ h2)

set_option maxHeartbeats 1600000 in
/-- **Theorem 2 of Ábrego, Balogh, Fernández-Merchant, Leaños & Salazar (2007)**:
for any `HalfPeriod n` and any `k` with `2 * k + 2 < n`,
`3 * (k + 2).choose 2 + ∑ j ∈ range (k + 1), (3 * j + 3 - n) ≤ S.Nle k`. -/
public theorem abfls_k_edge_bound : ∀ {n : ℕ} (S : HalfPeriod n) {k : ℕ},
    2 * k + 2 < n →
    3 * (k + 2).choose 2 + ∑ j ∈ range (k + 1), (3 * j + 3 - n) ≤ S.Nle k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S k hk
    by_cases htriv : 3 * k + 3 ≤ n
    · have hzero : ∑ j ∈ range (k + 1), (3 * j + 3 - n) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [mem_range] at hj; omega
      rw [hzero, add_zero]
      exact HalfPeriod.k_edge_bound n S k hk
    · push Not at htriv
      have hk1 : 1 ≤ k := by omega
      have hn5 : 5 ≤ n := by omega
      obtain ⟨m2, rfl⟩ : ∃ m2, n = m2 + 3 := ⟨n - 3, by omega⟩
      have hm2 : 2 ≤ m2 := by omega
      obtain ⟨S', t1', t2', hNle_le, ht12', h0_before, h0_t1'_succ, h0_t2'_cast, h0_after,
        hq_before, hq_t2'_succ, hr_t1'_cast', hr_anti', hr_after'⟩ :=
        shifted_three_extreme (m := m2 + 2) (by omega) S
      -- Normalize ⟨m2 + 2 - 1, _⟩ to ⟨m2 + 1, _⟩ once and for all
      let p0 : Fin (m2 + 3) := 0
      let q0 : Fin (m2 + 3) := Fin.last (m2 + 2)
      let r0 : Fin (m2 + 3) := ⟨m2 + 1, by omega⟩
      have hr0_eq : (⟨m2 + 2 - 1, by omega⟩ : Fin (m2 + 3)) = r0 := Fin.ext (by simp [r0])
      have hr_t1'_cast : S'.pos t1'.castSucc r0 = ⟨1, by omega⟩ := by rw [← hr0_eq]; exact hr_t1'_cast'
      have hr_anti : ∀ u1 u2 : Fin (S'.N + 1), u1 ≤ u2 → u2 ≤ t1'.succ →
          S'.pos u2 r0 ≤ S'.pos u1 r0 := by rw [← hr0_eq]; exact hr_anti'
      have hr_after : ∀ u : Fin (S'.N + 1), t1'.succ ≤ u → u.val < S'.N →
          S'.pos u r0 = 0 := by rw [← hr0_eq]; exact hr_after'
      refine le_trans ?_ (hNle_le k hk)
      rw [S'.Nle_eq_card_inBand hk]
      let B : Finset (Fin S'.N) := Finset.univ.filter (fun u : Fin S'.N => inBand (m2 + 3) k (S'.col u) = true)
      let involves3 (u : Fin S'.N) : Prop :=
        let a := S'.perm u.castSucc ⟨S'.col u, by have := S'.hcol u; omega⟩
        let b := S'.perm u.castSucc ⟨S'.col u + 1, S'.hcol u⟩
        a = p0 ∨ b = p0 ∨ a = q0 ∨ b = q0 ∨ a = r0 ∨ b = r0
      classical
      let B1 : Finset (Fin S'.N) := B.filter involves3
      -- Part 1: 6 * k + 3 ≤ B1.card
      have hB1_card : 6 * k + 3 ≤ B1.card := by
        let B1_a := B1.filter (fun u => u.val < t1'.val)
        let B1_b := B1.filter (fun u => t1'.val ≤ u.val ∧ u.val ≤ t2'.val)
        let B1_c := B1.filter (fun u => t2'.val < u.val)
        have hdisj_ab : Disjoint B1_a B1_b := by
          rw [Finset.disjoint_left]; intro u h1 h2; simp only [B1_a, B1_b, Finset.mem_filter] at h1 h2; omega
        have hdisj_abc : Disjoint (B1_a ∪ B1_b) B1_c := by
          rw [Finset.disjoint_left]; intro u h1 h2
          simp only [B1_a, B1_b, B1_c, Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h1 with h1 | h1 <;> omega
        have hsub : B1_a ∪ B1_b ∪ B1_c ⊆ B1 := by
          intro u hu
          simp only [B1_a, B1_b, B1_c, Finset.mem_union, Finset.mem_filter] at hu
          rcases hu with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
        have hsum_le : B1_a.card + B1_b.card + B1_c.card ≤ B1.card := by
          rw [← Finset.card_union_of_disjoint hdisj_ab, ← Finset.card_union_of_disjoint hdisj_abc]
          exact Finset.card_le_card hsub
        have hN_pos : 0 < S'.N := N_pos_of_two_le S' (by omega)
        have h_a : 2 * k ≤ B1_a.card := by
          let cols : Finset ℕ := Ico 1 (k + 1) ∪ Ico (m2 + 1 - k) (m2 + 1)
          have hcols_card : cols.card = 2 * k := by
            rw [Finset.card_union_of_disjoint]
            · simp only [Nat.card_Ico]; omega
            · rw [Finset.disjoint_left]; intro c h1 h2; simp only [mem_Ico] at h1 h2; omega
          have hex : ∀ c ∈ cols, ∃ u : Fin S'.N, u ∈ B1_a ∧ S'.col u = c := by
            intro c hc
            simp only [cols, Finset.mem_union, mem_Ico] at hc
            have h0 : c < (S'.pos ⟨0, by omega⟩ r0).val := by rw [S'.pos_start]; simp [r0]; omega
            have ht1 : (S'.pos ⟨t1'.val, by omega⟩ r0).val ≤ c := by
              have : (⟨t1'.val, by omega⟩ : Fin (S'.N + 1)) = t1'.castSucc := Fin.ext rfl
              rw [this, hr_t1'_cast]; simp; omega
            obtain ⟨u, _, hu2, hpos1, hpos2⟩ :=
              first_crossing_down_ivl (fun i => (S'.pos i r0).val) (pos_step_down S' r0)
                (Nat.zero_le _) (by omega) h0 ht1
            obtain ⟨hcol, hperm⟩ := move_left_of_pos_step S' hpos1 hpos2
            refine ⟨u, ?_, hcol⟩
            simp only [B1_a, B1, B, Finset.mem_filter, inBand]
            refine ⟨⟨?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hperm))))⟩, hu2⟩
            rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> simp <;> omega
          have hmap : ∀ c : ℕ, ∃ u : Fin S'.N, c ∈ cols → u ∈ B1_a ∧ S'.col u = c := by
            intro c; by_cases hc : c ∈ cols
            · obtain ⟨u, hu⟩ := hex c hc; exact ⟨u, fun _ => hu⟩
            · exact ⟨⟨0, hN_pos⟩, fun h => (hc h).elim⟩
          choose g hg using hmap
          rw [← hcols_card]
          refine Finset.card_le_card_of_injOn g ?_ ?_
          · intro c hc; rw [Finset.mem_coe] at hc ⊢; exact (hg c hc).1
          · intro c1 hc1 c2 hc2 heq; rw [Finset.mem_coe] at hc1 hc2
            have h1 := (hg c1 hc1).2; have h2 := (hg c2 hc2).2; rw [heq] at h1; exact h1.symm.trans h2
        have h_b : 2 * k + 2 ≤ B1_b.card := by
          let cols : Finset ℕ := Ico 0 (k + 1) ∪ Ico (m2 + 1 - k) (m2 + 2)
          have hcols_card : cols.card = 2 * k + 2 := by
            rw [Finset.card_union_of_disjoint]
            · simp only [Nat.card_Ico]; omega
            · rw [Finset.disjoint_left]; intro c h1 h2; simp only [mem_Ico] at h1 h2; omega
          have hex : ∀ c ∈ cols, ∃ u : Fin S'.N, u ∈ B1_b ∧ S'.col u = c := by
            intro c hc
            simp only [cols, Finset.mem_union, mem_Ico] at hc
            have ht1 : (S'.pos ⟨t1'.val, by omega⟩ p0).val ≤ c := by
              have : (⟨t1'.val, by omega⟩ : Fin (S'.N + 1)) = t1'.castSucc := Fin.ext rfl
              rw [this, h0_before t1'.castSucc le_rfl]; simp
            have ht2 : c < (S'.pos ⟨t2'.val + 1, by omega⟩ p0).val := by
              have : (⟨t2'.val + 1, by omega⟩ : Fin (S'.N + 1)) = t2'.succ := Fin.ext rfl
              rw [this, h0_after t2'.succ le_rfl]; simp; omega
            obtain ⟨u, hu1, hu2, hpos1, hpos2⟩ :=
              first_crossing_up_ivl (fun i => (S'.pos i p0).val) (pos_step_up S' p0)
                (by omega) (by omega) ht1 ht2
            obtain ⟨hcol, hperm⟩ := move_right_of_pos_step S' hpos1 hpos2
            refine ⟨u, ?_, hcol⟩
            simp only [B1_b, B1, B, Finset.mem_filter, inBand]
            refine ⟨⟨?_, Or.inl hperm⟩, hu1, by omega⟩
            rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> simp <;> omega
          have hmap : ∀ c : ℕ, ∃ u : Fin S'.N, c ∈ cols → u ∈ B1_b ∧ S'.col u = c := by
            intro c; by_cases hc : c ∈ cols
            · obtain ⟨u, hu⟩ := hex c hc; exact ⟨u, fun _ => hu⟩
            · exact ⟨⟨0, hN_pos⟩, fun h => (hc h).elim⟩
          choose g hg using hmap
          rw [← hcols_card]
          refine Finset.card_le_card_of_injOn g ?_ ?_
          · intro c hc; rw [Finset.mem_coe] at hc ⊢; exact (hg c hc).1
          · intro c1 hc1 c2 hc2 heq; rw [Finset.mem_coe] at hc1 hc2
            have h1 := (hg c1 hc1).2; have h2 := (hg c2 hc2).2; rw [heq] at h1; exact h1.symm.trans h2
        have h_c : 2 * k + 1 ≤ B1_c.card := by
          let cols : Finset ℕ := Ico 0 (k + 1) ∪ Ico (m2 + 1 - k) (m2 + 1)
          have hcols_card : cols.card = 2 * k + 1 := by
            rw [Finset.card_union_of_disjoint]
            · simp only [Nat.card_Ico]; omega
            · rw [Finset.disjoint_left]; intro c h1 h2; simp only [mem_Ico] at h1 h2; omega
          have hex : ∀ c ∈ cols, ∃ u : Fin S'.N, u ∈ B1_c ∧ S'.col u = c := by
            intro c hc
            simp only [cols, Finset.mem_union, mem_Ico] at hc
            have ht2 : c < (S'.pos ⟨t2'.val + 1, by omega⟩ q0).val := by
              have : (⟨t2'.val + 1, by omega⟩ : Fin (S'.N + 1)) = t2'.succ := Fin.ext rfl
              rw [this, hq_t2'_succ]; simp; omega
            have hN : (S'.pos ⟨S'.N, by omega⟩ q0).val ≤ c := by
              rw [S'.pos_end]; simp [q0, Fin.rev]
            obtain ⟨u, hu1, _, hpos1, hpos2⟩ :=
              first_crossing_down_ivl (fun i => (S'.pos i q0).val) (pos_step_down S' q0)
                (by omega) le_rfl ht2 hN
            obtain ⟨hcol, hperm⟩ := move_left_of_pos_step S' hpos1 hpos2
            refine ⟨u, ?_, hcol⟩
            simp only [B1_c, B1, B, Finset.mem_filter, inBand]
            refine ⟨⟨?_, Or.inr (Or.inr (Or.inr (Or.inl hperm)))⟩, by omega⟩
            rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> simp <;> omega
          have hmap : ∀ c : ℕ, ∃ u : Fin S'.N, c ∈ cols → u ∈ B1_c ∧ S'.col u = c := by
            intro c; by_cases hc : c ∈ cols
            · obtain ⟨u, hu⟩ := hex c hc; exact ⟨u, fun _ => hu⟩
            · exact ⟨⟨0, hN_pos⟩, fun h => (hc h).elim⟩
          choose g hg using hmap
          rw [← hcols_card]
          refine Finset.card_le_card_of_injOn g ?_ ?_
          · intro c hc; rw [Finset.mem_coe] at hc ⊢; exact (hg c hc).1
          · intro c1 hc1 c2 hc2 heq; rw [Finset.mem_coe] at hc1 hc2
            have h1 := (hg c1 hc1).2; have h2 := (hg c2 hc2).2; rw [heq] at h1; exact h1.symm.trans h2
        omega
      -- Part 2 & 3: Delete {p0, q0, r0} -> Λ : HalfPeriod m2, emb : Fin Λ.N ↪o Fin S'.N
      obtain ⟨Λ, emb, hemb_avoid, hemb_col⟩ := delete_three_elems S'
      have ht1'_perm : S'.perm t1'.castSucc ⟨S'.col t1', by have := S'.hcol t1'; omega⟩ = 0 :=
        (move_right_of_pos_step S' (r := 0)
          (by rw [h0_before t1'.castSucc le_rfl]; rfl)
          (by rw [h0_t1'_succ])).2
      have ht2'_perm : S'.perm t2'.castSucc ⟨S'.col t2', by have := S'.hcol t2'; omega⟩ = 0 :=
        (move_right_of_pos_step S' (r := m2 + 1)
          (by rw [h0_t2'_cast]; simp)
          (by rw [h0_after t2'.succ le_rfl]; rfl)).2
      have hne_t1 : ∀ u : Fin Λ.N, (emb u).val ≠ t1'.val := fun u heq =>
        ne_of_perm_left (hemb_avoid u).1 ht1'_perm (Fin.ext heq)
      have hne_t2 : ∀ u : Fin Λ.N, (emb u).val ≠ t2'.val := fun u heq =>
        ne_of_perm_left (hemb_avoid u).1 ht2'_perm (Fin.ext heq)
      have hcol_bounds : ∀ u : Fin Λ.N,
          Λ.col u + 1 ≤ S'.col (emb u) ∧ S'.col (emb u) ≤ Λ.col u + 2 := by
        intro u
        have ⟨hd0, hdq, hdr, hceq⟩ := hemb_col u
        have hcol_lt := S'.hcol (emb u)
        by_cases h1 : (emb u).val < t1'.val
        · have hp0 : S'.pos (emb u).castSucc 0 = 0 := h0_before (emb u).castSucc (by change (emb u).val ≤ t1'.val; omega)
          have hq0 : S'.pos (emb u).castSucc (Fin.last (m2 + 2)) = Fin.last (m2 + 2) := hq_before (emb u).castSucc (by change (emb u).val ≤ t2'.val; omega)
          have h0_lt : (S'.pos (emb u).castSucc 0).val < S'.col (emb u) := by rw [hp0] at hd0 ⊢; simp at hd0 ⊢; omega
          have hq_gt : ¬ ((S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val < S'.col (emb u)) := by rw [hq0]; simp; omega
          simp only [h0_lt, hq_gt, ↓reduceIte] at hceq
          split_ifs at hceq <;> omega
        · by_cases h2 : (emb u).val < t2'.val
          · have hne1 := hne_t1 u
            have hr0 : S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩ = 0 := hr_after (emb u).castSucc (by change t1'.val + 1 ≤ (emb u).val; omega) (emb u).isLt
            have hq0 : S'.pos (emb u).castSucc (Fin.last (m2 + 2)) = Fin.last (m2 + 2) := hq_before (emb u).castSucc (by change (emb u).val ≤ t2'.val; omega)
            have hr_lt : (S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val < S'.col (emb u) := by rw [hr0] at hdr ⊢; simp at hdr ⊢; omega
            have hq_gt : ¬ ((S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val < S'.col (emb u)) := by rw [hq0]; simp; omega
            simp only [hr_lt, hq_gt, ↓reduceIte] at hceq
            split_ifs at hceq <;> omega
          · have hne2 := hne_t2 u
            have hr0 : S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩ = 0 := hr_after (emb u).castSucc (by change t1'.val + 1 ≤ (emb u).val; omega) (emb u).isLt
            have hp0 : S'.pos (emb u).castSucc 0 = Fin.last (m2 + 2) := h0_after (emb u).castSucc (by change t2'.val + 1 ≤ (emb u).val; omega)
            have hr_lt : (S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val < S'.col (emb u) := by rw [hr0] at hdr ⊢; simp at hdr ⊢; omega
            have hp_gt : ¬ ((S'.pos (emb u).castSucc 0).val < S'.col (emb u)) := by rw [hp0]; simp; omega
            simp only [hr_lt, hp_gt, ↓reduceIte] at hceq
            split_ifs at hceq <;> omega
      -- Part 2: B2
      let F_ih : Finset (Fin Λ.N) :=
        if k = 1 then ∅ else Finset.univ.filter (fun u : Fin Λ.N => inBand m2 (k - 2) (Λ.col u) = true)
      let B2 : Finset (Fin S'.N) := F_ih.image emb
      have hB2_card : (if k = 1 then 0 else 3 * k.choose 2 + ∑ j ∈ range (k - 1), (3 * j + 3 - m2)) ≤ B2.card := by
        rw [Finset.card_image_of_injective _ emb.injective]
        split_ifs with hk_eq
        · simp [F_ih, hk_eq]
        · simp only [F_ih, hk_eq, ↓reduceIte]
          have hk2 : 2 * (k - 2) + 2 < m2 := by omega
          rw [← Λ.Nle_eq_card_inBand hk2]
          have hih := ih m2 (by omega) Λ (k := k - 2) hk2
          have heq1 : k - 2 + 2 = k := by omega
          have heq2 : k - 2 + 1 = k - 1 := by omega
          rw [heq1, heq2] at hih
          exact hih
      have hB2_sub : B2 ⊆ B := by
        intro t ht
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
        have ⟨hb1, hb2⟩ := hcol_bounds u
        by_cases hk_eq : k = 1
        · simp [F_ih, hk_eq] at hu
        · have hu' : inBand m2 (k - 2) (Λ.col u) = true := by
            simp only [F_ih, hk_eq, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hu
          simp only [inBand, decide_eq_true_eq] at hu'
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [inBand, decide_eq_true_eq]
          rcases hu' with hle | hge
          · left; omega
          · right; omega
      -- Part 3: u_s, u_t, u_w and B3
      have hr0_start : k < (S'.pos ⟨0, by omega⟩ r0).val := by rw [S'.pos_start]; simp [r0]; omega
      have hr0_t1 : (S'.pos ⟨t1'.val, by omega⟩ r0).val ≤ k := by
        have : (⟨t1'.val, by omega⟩ : Fin (S'.N + 1)) = t1'.castSucc := Fin.ext rfl
        rw [this, hr_t1'_cast]; simp; omega
      obtain ⟨u_s, _, hu_s_lt, hus1, hus2⟩ :=
        first_crossing_down_ivl (fun i => (S'.pos i r0).val) (pos_step_down S' r0)
          (Nat.zero_le _) (by omega) hr0_start hr0_t1
      have hp0_t1 : (S'.pos ⟨t1'.val + 1, by omega⟩ p0).val ≤ m2 - k := by
        have : (⟨t1'.val + 1, by omega⟩ : Fin (S'.N + 1)) = t1'.succ := Fin.ext rfl
        rw [this, h0_t1'_succ]; simp; omega
      have hp0_t2 : m2 - k < (S'.pos ⟨t2'.val, by omega⟩ p0).val := by
        have : (⟨t2'.val, by omega⟩ : Fin (S'.N + 1)) = t2'.castSucc := Fin.ext rfl
        rw [this, h0_t2'_cast]; simp
      obtain ⟨u_t, hu_t_ge, hu_t_lt, hut1, hut2⟩ :=
        first_crossing_up_ivl (fun i => (S'.pos i p0).val) (pos_step_up S' p0)
          (by omega) (by omega) hp0_t1 hp0_t2
      have hq0_t2 : k < (S'.pos ⟨t2'.val + 1, by omega⟩ q0).val := by
        have : (⟨t2'.val + 1, by omega⟩ : Fin (S'.N + 1)) = t2'.succ := Fin.ext rfl
        rw [this, hq_t2'_succ]; simp; omega
      have hq0_N : (S'.pos ⟨S'.N, by omega⟩ q0).val ≤ k := by
        rw [S'.pos_end]; simp [q0, Fin.rev]
      obtain ⟨u_w, hu_w_ge, hu_w_lt, huw1, huw2⟩ :=
        first_crossing_down_ivl (fun i => (S'.pos i q0).val) (pos_step_down S' q0)
          (by omega) le_rfl hq0_t2 hq0_N
      have hus_perm : S'.perm u_s.castSucc ⟨S'.col u_s + 1, S'.hcol u_s⟩ = r0 :=
        (move_left_of_pos_step S' hus1 hus2).2
      have hut_perm : S'.perm u_t.castSucc ⟨S'.col u_t, by have := S'.hcol u_t; omega⟩ = p0 :=
        (move_right_of_pos_step S' hut1 hut2).2
      have huw_perm : S'.perm u_w.castSucc ⟨S'.col u_w + 1, S'.hcol u_w⟩ = q0 :=
        (move_left_of_pos_step S' huw1 huw2).2
      let s_val := u_s.val + 1
      let t_val := u_t.val + 1
      let w_val := u_w.val + 1
      let s' := (Finset.univ.filter (fun u : Fin Λ.N => (emb u).val < s_val)).card
      let t' := (Finset.univ.filter (fun u : Fin Λ.N => (emb u).val < t_val)).card
      let w' := (Finset.univ.filter (fun u : Fin Λ.N => (emb u).val < w_val)).card
      have hs'_le_t' : s' ≤ t' := Finset.card_le_card (by
        intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega)
      have ht'_le_w' : t' ≤ w' := Finset.card_le_card (by
        intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega)
      have hw'_le_N : w' ≤ Λ.N := by
        calc w' ≤ (Finset.univ : Finset (Fin Λ.N)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = Λ.N := by simp
      let F1 : Finset (Fin Λ.N) := Finset.univ.filter (fun u => 0 ≤ u.val ∧ u.val < s' ∧ Λ.col u = k - 1)
      let F2 : Finset (Fin Λ.N) := Finset.univ.filter (fun u => s' ≤ u.val ∧ u.val < t' ∧ Λ.col u = m2 - 1 - k)
      let F3 : Finset (Fin Λ.N) := Finset.univ.filter (fun u => t' ≤ u.val ∧ u.val < w' ∧ Λ.col u = k - 1)
      let F4 : Finset (Fin Λ.N) := Finset.univ.filter (fun u => w' ≤ u.val ∧ u.val < Λ.N ∧ Λ.col u = m2 - 1 - k)
      let F_p5 := F1 ∪ F2 ∪ F3 ∪ F4
      let B3 : Finset (Fin S'.N) := F_p5.image emb
      have hB3_card : 3 * k + 3 - (m2 + 3) ≤ B3.card := by
        rw [Finset.card_image_of_injective _ emb.injective]
        have hd12 : Disjoint F1 F2 := by
          rw [Finset.disjoint_left]; intro u h1 h2; simp only [F1, F2, Finset.mem_filter] at h1 h2; omega
        have hd123 : Disjoint (F1 ∪ F2) F3 := by
          rw [Finset.disjoint_left]; intro u h1 h2
          simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
        have hd1234 : Disjoint (F1 ∪ F2 ∪ F3) F4 := by
          rw [Finset.disjoint_left]; intro u h1 h2
          simp only [F1, F2, F3, F4, Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h1 with (h1 | h1) | h1 <;> omega
        have hcard_eq : F_p5.card = Λ.chIvl 0 s' (k - 1) + Λ.chIvl s' t' (m2 - 1 - k) +
            Λ.chIvl t' w' (k - 1) + Λ.chIvl w' Λ.N (m2 - 1 - k) := by
          simp only [F_p5]
          rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
            Finset.card_union_of_disjoint hd12]
          rfl
        rw [hcard_eq]
        have hp5 := chIvl_four_ivl_prop5 Λ hm2 hs'_le_t' ht'_le_w' hw'_le_N hk1 (by omega)
        omega
      have hB3_sub : B3 ⊆ B := by
        intro t ht
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
        have ⟨hd0, hdq, hdr, hceq⟩ := hemb_col u
        have ⟨hb1, hb2⟩ := hcol_bounds u
        have havoid := hemb_avoid u
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [inBand, decide_eq_true_eq]
        simp only [F_p5, F1, F2, F3, F4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        dsimp only [p0] at hut1 hut2
        dsimp only [q0] at huw1 huw2
        dsimp only [r0] at hus1 hus2
        clear ht B3 B1 B2 F_ih hB1_card hB2_card hB2_sub hB3_card F_p5 F1 F2 F3 F4
        rcases hu with ((⟨_, hu_lt, hcolu⟩ | ⟨hu_ge, hu_lt, hcolu⟩) | ⟨hu_ge, hu_lt, hcolu⟩) | ⟨hu_ge, _, hcolu⟩
        · have hlt_s : (emb u).val < s_val := (orderEmb_lt_card_iff emb s_val u).mp hu_lt
          have hne_us : emb u ≠ u_s := ne_of_perm_right havoid.2.2.2.2.2 hus_perm
          have hle_us : (emb u).castSucc ≤ u_s.castSucc := by
            change (emb u).val ≤ u_s.val; have : (emb u).val ≠ u_s.val := fun h => hne_us (Fin.ext h); omega
          have hr_ge : k + 1 ≤ (S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val := by
            have : (S'.pos u_s.castSucc r0).val ≤ (S'.pos (emb u).castSucc r0).val :=
              hr_anti (emb u).castSucc u_s.castSucc hle_us (by change u_s.val ≤ t1'.val + 1; omega)
            dsimp only [r0] at this; rw [hus1] at this; exact this
          have hp0 : S'.pos (emb u).castSucc 0 = 0 := h0_before (emb u).castSucc (by change (emb u).val ≤ t1'.val; omega)
          have hq0 : S'.pos (emb u).castSucc (Fin.last (m2 + 2)) = Fin.last (m2 + 2) := hq_before (emb u).castSucc (by change (emb u).val ≤ t2'.val; omega)
          have h0_lt : (S'.pos (emb u).castSucc 0).val < S'.col (emb u) := by rw [hp0] at hd0 ⊢; simp at hd0 ⊢; omega
          have hq_gt : ¬ ((S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val < S'.col (emb u)) := by rw [hq0]; simp; omega
          have hr_gt : ¬ ((S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val < S'.col (emb u)) := by omega
          simp only [h0_lt, hq_gt, hr_gt, ↓reduceIte] at hceq
          left; omega
        · have hge_s : ¬ ((emb u).val < s_val) := fun h => by
            have := (orderEmb_lt_card_iff emb s_val u).mpr h; omega
          have hlt_t : (emb u).val < t_val := (orderEmb_lt_card_iff emb t_val u).mp hu_lt
          have hne_ut : emb u ≠ u_t := ne_of_perm_left havoid.1 hut_perm
          by_cases hlt1 : (emb u).val < t1'.val
          · have hr_le : (S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val ≤ k := by
              have : (S'.pos (emb u).castSucc r0).val ≤ (S'.pos u_s.succ r0).val :=
                hr_anti u_s.succ (emb u).castSucc (by change u_s.val + 1 ≤ (emb u).val; omega)
                  (by change (emb u).val ≤ t1'.val + 1; omega)
              dsimp only [r0] at this; rw [hus2] at this; exact this
            have hp0 : S'.pos (emb u).castSucc 0 = 0 := h0_before (emb u).castSucc (by change (emb u).val ≤ t1'.val; omega)
            have hq0 : S'.pos (emb u).castSucc (Fin.last (m2 + 2)) = Fin.last (m2 + 2) := hq_before (emb u).castSucc (by change (emb u).val ≤ t2'.val; omega)
            have h0_lt : (S'.pos (emb u).castSucc 0).val < S'.col (emb u) := by rw [hp0] at hd0 ⊢; simp at hd0 ⊢; omega
            have hq_gt : ¬ ((S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val < S'.col (emb u)) := by rw [hq0]; simp; omega
            have hr_lt : (S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val < S'.col (emb u) := by omega
            have hr_ne0 : (S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val ≠ 0 := by
              intro h
              have hne : (0 : Fin (m2 + 3)) ≠ ⟨m2 + 1, by omega⟩ := fun h0 => by have := congrArg Fin.val h0; simp at this
              exact (S'.perm (emb u).castSucc).symm.injective.ne hne (by change S'.pos _ _ = S'.pos _ _; rw [hp0]; exact Fin.ext h.symm)
            simp only [h0_lt, hq_gt, hr_lt, ↓reduceIte] at hceq
            right; omega
          · have hne1 := hne_t1 u
            have hp_le : (S'.pos (emb u).castSucc 0).val ≤ m2 - k := by
              have : (S'.pos (emb u).castSucc p0).val ≤ (S'.pos u_t.castSucc p0).val :=
                S'.pos_zero_mono (show (emb u).castSucc ≤ u_t.castSucc by
                  change (emb u).val ≤ u_t.val; have : (emb u).val ≠ u_t.val := fun h => hne_ut (Fin.ext h); omega)
              dsimp only [p0] at this; rw [hut1] at this; exact this
            have hr0 : S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩ = 0 := hr_after (emb u).castSucc (by change t1'.val + 1 ≤ (emb u).val; omega) (emb u).isLt
            have hq0 : S'.pos (emb u).castSucc (Fin.last (m2 + 2)) = Fin.last (m2 + 2) := hq_before (emb u).castSucc (by change (emb u).val ≤ t2'.val; omega)
            have hr_lt : (S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val < S'.col (emb u) := by rw [hr0] at hdr ⊢; simp at hdr ⊢; omega
            have hq_gt : ¬ ((S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val < S'.col (emb u)) := by rw [hq0]; simp; omega
            have hp_lt : (S'.pos (emb u).castSucc 0).val < S'.col (emb u) := by omega
            have hp_ne0 : (S'.pos (emb u).castSucc 0).val ≠ 0 := by
              intro h
              have hne : (0 : Fin (m2 + 3)) ≠ ⟨m2 + 1, by omega⟩ := fun h0 => by have := congrArg Fin.val h0; simp at this
              exact (S'.perm (emb u).castSucc).symm.injective.ne hne (by change S'.pos _ _ = S'.pos _ _; rw [hr0]; exact Fin.ext h)
            simp only [hr_lt, hq_gt, hp_lt, ↓reduceIte] at hceq
            right; omega
        · have hge_t : ¬ ((emb u).val < t_val) := fun h => by
            have := (orderEmb_lt_card_iff emb t_val u).mpr h; omega
          have hlt_w : (emb u).val < w_val := (orderEmb_lt_card_iff emb w_val u).mp hu_lt
          have hne_uw : emb u ≠ u_w := ne_of_perm_right havoid.2.2.2.1 huw_perm
          by_cases hlt2 : (emb u).val < t2'.val
          · have hp_ge : m2 + 1 - k ≤ (S'.pos (emb u).castSucc 0).val := by
              have : (S'.pos u_t.succ p0).val ≤ (S'.pos (emb u).castSucc p0).val :=
                S'.pos_zero_mono (show u_t.succ ≤ (emb u).castSucc by change u_t.val + 1 ≤ (emb u).val; omega)
              dsimp only [p0] at this; rw [hut2] at this; exact Nat.le_trans (by clear * - hk; omega : m2 + 1 - k ≤ m2 - k + 1) this
            have hr0 : S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩ = 0 := hr_after (emb u).castSucc (by change t1'.val + 1 ≤ (emb u).val; omega) (emb u).isLt
            have hq0 : S'.pos (emb u).castSucc (Fin.last (m2 + 2)) = Fin.last (m2 + 2) := hq_before (emb u).castSucc (by change (emb u).val ≤ t2'.val; omega)
            have hr_lt : (S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val < S'.col (emb u) := by rw [hr0] at hdr ⊢; simp at hdr ⊢; omega
            have hq_gt : ¬ ((S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val < S'.col (emb u)) := by rw [hq0]; simp; omega
            have hp_gt : ¬ ((S'.pos (emb u).castSucc 0).val < S'.col (emb u)) := by omega
            simp only [hr_lt, hq_gt, hp_gt, ↓reduceIte] at hceq
            left; omega
          · have hne2 := hne_t2 u
            have hq_ge : k + 1 ≤ (S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val := by
              have : (S'.pos u_w.castSucc q0).val ≤ (S'.pos (emb u).castSucc q0).val :=
                S'.pos_last_anti (show (emb u).castSucc ≤ u_w.castSucc by
                  change (emb u).val ≤ u_w.val; have : (emb u).val ≠ u_w.val := fun h => hne_uw (Fin.ext h); omega)
              dsimp only [q0] at this; rw [huw1] at this; exact this
            have hr0 : S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩ = 0 := hr_after (emb u).castSucc (by change t1'.val + 1 ≤ (emb u).val; omega) (emb u).isLt
            have hp0 : S'.pos (emb u).castSucc 0 = Fin.last (m2 + 2) := h0_after (emb u).castSucc (by change t2'.val + 1 ≤ (emb u).val; omega)
            have hr_lt : (S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val < S'.col (emb u) := by rw [hr0] at hdr ⊢; simp at hdr ⊢; omega
            have hp_gt : ¬ ((S'.pos (emb u).castSucc 0).val < S'.col (emb u)) := by rw [hp0]; simp; omega
            have hq_gt : ¬ ((S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val < S'.col (emb u)) := by omega
            simp only [hr_lt, hp_gt, hq_gt, ↓reduceIte] at hceq
            left; omega
        · have hge_w : ¬ ((emb u).val < w_val) := fun h => by
            have := (orderEmb_lt_card_iff emb w_val u).mpr h; omega
          have hq_le : (S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val ≤ k := by
            have : (S'.pos (emb u).castSucc q0).val ≤ (S'.pos u_w.succ q0).val :=
              S'.pos_last_anti (show u_w.succ ≤ (emb u).castSucc by change u_w.val + 1 ≤ (emb u).val; omega)
            dsimp only [q0] at this; rw [huw2] at this; exact this
          have hr0 : S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩ = 0 := hr_after (emb u).castSucc (by change t1'.val + 1 ≤ (emb u).val; omega) (emb u).isLt
          have hp0 : S'.pos (emb u).castSucc 0 = Fin.last (m2 + 2) := h0_after (emb u).castSucc (by change t2'.val + 1 ≤ (emb u).val; omega)
          have hr_lt : (S'.pos (emb u).castSucc ⟨m2 + 1, by omega⟩).val < S'.col (emb u) := by rw [hr0] at hdr ⊢; simp at hdr ⊢; omega
          have hp_gt : ¬ ((S'.pos (emb u).castSucc 0).val < S'.col (emb u)) := by rw [hp0]; simp; omega
          have hq_lt : (S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val < S'.col (emb u) := by omega
          have hq_ne0 : (S'.pos (emb u).castSucc (Fin.last (m2 + 2))).val ≠ 0 := by
            intro h
            have hne : (Fin.last (m2 + 2) : Fin (m2 + 3)) ≠ ⟨m2 + 1, by omega⟩ := fun h0 => by
              have := congrArg Fin.val h0; simp at this
            exact (S'.perm (emb u).castSucc).symm.injective.ne hne (by change S'.pos _ _ = S'.pos _ _; rw [hr0]; exact Fin.ext h)
          simp only [hr_lt, hp_gt, hq_lt, ↓reduceIte] at hceq
          right; omega
      -- Combine B1, B2, B3 as pairwise disjoint subsets of B
      have hdisj12 : Disjoint B1 B2 := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        have hinv := (Finset.mem_filter.mp ht1).2
        have hav := hemb_avoid u
        rcases hinv with h | h | h | h | h | h
        · exact hav.1 h
        · exact hav.2.1 h
        · exact hav.2.2.1 h
        · exact hav.2.2.2.1 h
        · exact hav.2.2.2.2.1 h
        · exact hav.2.2.2.2.2 h
      have hdisj123 : Disjoint (B1 ∪ B2) B3 := by
        rw [Finset.disjoint_left]
        intro t ht12 ht3
        obtain ⟨u, hu3, rfl⟩ := Finset.mem_image.mp ht3
        rcases Finset.mem_union.mp ht12 with ht1 | ht2
        · have hinv := (Finset.mem_filter.mp ht1).2
          have hav := hemb_avoid u
          rcases hinv with h | h | h | h | h | h
          · exact hav.1 h
          · exact hav.2.1 h
          · exact hav.2.2.1 h
          · exact hav.2.2.2.1 h
          · exact hav.2.2.2.2.1 h
          · exact hav.2.2.2.2.2 h
        · obtain ⟨v, hv2, heq⟩ := Finset.mem_image.mp ht2
          have huv : v = u := emb.injective heq
          subst huv
          by_cases hk_eq : k = 1
          · simp [F_ih, hk_eq] at hv2
          · simp only [F_ih, hk_eq, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, inBand,
              decide_eq_true_eq] at hv2
            simp only [F_p5, F1, F2, F3, F4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu3
            rcases hu3 with ((⟨_, _, hc⟩ | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩ <;>
              rcases hv2 with hle | hge <;> omega
      have hsub_all : B1 ∪ B2 ∪ B3 ⊆ B :=
        Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) hB2_sub) hB3_sub
      have htotal : B1.card + B2.card + B3.card ≤ B.card := by
        rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123]
        exact Finset.card_le_card hsub_all
      have hrec := E_thm2_rec (n := m2 + 3) hk1 hk
      have hsub_eq : m2 + 3 - 3 = m2 := by omega
      rw [hsub_eq] at hrec
      change _ ≤ B.card
      omega

end LeapsInBounds.Proofs.RectilinearCrossingKEdge.HalfPeriod


/-! ## Section E: ABFLS (2007) Lower Bound on Rectilinear Crossing Number -/

namespace LeapsInBounds.Proofs.RectilinearCrossingABFLS

open Finset RectilinearCrossing LeapsInBounds.Proofs.RectilinearCrossingKEdge

/-- The Theorem 2 `(≤ k)`-edge lower bound of Ábrego, Balogh, Fernández-Merchant, Leaños & Salazar (2007). -/
@[expose] public def E_thm2 (n k : ℕ) : ℕ :=
  3 * (k + 2).choose 2 + ∑ j ∈ range (k + 1), (3 * j + 3 - n)

/-- The ABFLS (2007) lower bound on the rectilinear crossing number of `K_n`. -/
@[expose] public def abflsBound (n : ℕ) : ℕ :=
  if n < 5 then 0
  else
    let m := (n - 2) / 2
    3 * n.choose 4 + (∑ k ∈ range m, (n - 2 * k - 3) * E_thm2 n k) - m * (n - 2 - m) * n.choose 2

/-- **Main Theorem**: `abflsBound n` is a valid lower bound on the rectilinear crossing number
of `K_n` for every `n : ℕ`. -/
public theorem lower_abfls (n : ℕ) : RectilinearCrossing.LowerBound n (abflsBound n) := by
  intro p hp
  by_cases hn : n < 5
  · simp [abflsBound, hn]
  · push Not at hn
    obtain ⟨r, hy, hgp, hsep_eq⟩ := exists_sorted_config p hp
    obtain ⟨S, hN, hcol_sum⟩ := halfPeriod_of_sorted r hy hgp
    have hcr := crossings_add_sep_ge p hp
    rw [← hsep_eq, ← hcol_sum] at hcr
    have hcr_z : 3 * (n.choose 4 : ℤ) ≤ (crossings p : ℤ) +
        ∑ t : Fin S.N, ((S.col t * (n - 2 - S.col t) : ℕ) : ℤ) := by
      exact_mod_cast hcr
    have hwb := sum_weighted_bound_gen (by omega) S hN (E_thm2 n) (fun k hk =>
      HalfPeriod.abfls_k_edge_bound S (by omega))
    dsimp only at hwb
    let m := (n - 2) / 2
    have hsum_cast : ((∑ k ∈ range m, (n - 2 * k - 3) * E_thm2 n k : ℕ) : ℤ) =
        ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (E_thm2 n k : ℤ)) := by
      push_cast; rfl
    have hres_z : (3 * (n.choose 4 : ℤ) +
        ((∑ k ∈ range m, (n - 2 * k - 3) * E_thm2 n k : ℕ) : ℤ) -
        ((m * (n - 2 - m) * n.choose 2 : ℕ) : ℤ)) ≤ (crossings p : ℤ) := by
      rw [hsum_cast]
      have hmul : ((m * (n - 2 - m) * n.choose 2 : ℕ) : ℤ) =
          ((m * (n - 2 - m) : ℕ) : ℤ) * (n.choose 2 : ℤ) := by push_cast; rfl
      rw [hmul]
      linarith
    have hdef : abflsBound n =
        3 * n.choose 4 + (∑ k ∈ range m, (n - 2 * k - 3) * E_thm2 n k) -
          m * (n - 2 - m) * n.choose 2 := by
      unfold abflsBound; simp [show ¬ (n < 5) by omega, m]
    rw [hdef]
    omega

end LeapsInBounds.Proofs.RectilinearCrossingABFLS
