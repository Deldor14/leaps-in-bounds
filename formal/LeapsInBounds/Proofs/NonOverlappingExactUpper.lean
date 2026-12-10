module

public import LeapsInBounds.Statements.NonOverlappingCode
import LeapsInBounds.Proofs.NonOverlappingDecomposition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Exact upper bounds for binary non-overlapping codes (`n = 11..17`)

Starting from `NonOverlappingDecomposition.exists_lr_decomposition` (Theorem 6 of
Fimmel et al. 2019 / Stanovnik–Moškon–Mraz 2024 / Blackburn 2026), we observe that
for `h = n / 2`, every index `k ∈ [h + 1, n - 1]` appears only linearly in the
recurrences for `m ∈ [h + 1, n]`. Therefore, any sequence of weights `W : ℕ → ℕ`
satisfying `W n = 1` and
`W k ≥ max (∑ m ∈ Icc (k+1) n, W m * r (m-k)) (∑ m ∈ Icc (k+1) n, W m * l (m-k))`
for `h + 1 ≤ k ≤ n - 1` yields the algebraic upper bound
`∑ j ∈ Icc 1 (n - 1), l j * r (n - j) ≤ ∑ m ∈ Icc (h + 1) n, W m * constTerm h l r m`.

Using `l ↔ r` symmetry to fix `l 2 = 0, r 2 = 1`, we verify the exact upper bounds
for `n = 11..17` (`44, 81, 149, 274, 504, 927, 1705`) via an explicit certificate
tree `CertTree` storing concrete `T` sums and leaf weight witnesses, so Lean's
kernel checks every inequality in linear time on concrete `Nat` literals.
-/

namespace LeapsInBounds.Proofs.NonOverlappingExactUpper

open Finset LeapsInBounds.NonOverlappingCode
open LeapsInBounds.Proofs.NonOverlappingDecomposition

/-! ## Part 1: Algebraic half-length linear DP inequality -/

private def constTerm (h : ℕ) (l r : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc (m - h) h, l j * r (m - j)

private theorem sum_split_half {n m : ℕ} {l r : ℕ → ℕ}
    (hm_lo : n / 2 + 1 ≤ m) (hm_hi : m ≤ n) :
    ∑ j ∈ Finset.Icc 1 (m - 1), l j * r (m - j) =
      constTerm (n / 2) l r m +
      ∑ k ∈ Finset.Icc (n / 2 + 1) (m - 1), (r (m - k) * l k + l (m - k) * r k) := by
  set h := n / 2
  have hdisj_AB : Disjoint (Finset.Icc 1 (m - h - 1)) (Finset.Icc (m - h) h) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2; omega
  have hdisj_ABC : Disjoint (Finset.Icc 1 (m - h - 1) ∪ Finset.Icc (m - h) h) (Finset.Icc (h + 1) (m - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hx1
    rw [Finset.mem_Icc] at hx2
    omega
  have hunion : Finset.Icc 1 (m - 1) =
      (Finset.Icc 1 (m - h - 1) ∪ Finset.Icc (m - h) h) ∪ Finset.Icc (h + 1) (m - 1) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hunion, Finset.sum_union hdisj_ABC, Finset.sum_union hdisj_AB]
  have hA : ∑ j ∈ Finset.Icc 1 (m - h - 1), l j * r (m - j) =
      ∑ k ∈ Finset.Icc (h + 1) (m - 1), l (m - k) * r k := by
    refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Icc] at hj1 hj2; omega
    · intro k hk
      refine ⟨m - k, ?_, ?_⟩
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at hk; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hsub : m - (m - j) = j := by omega
      rw [hsub]
  have hC : ∑ j ∈ Finset.Icc (h + 1) (m - 1), l j * r (m - j) =
      ∑ k ∈ Finset.Icc (h + 1) (m - 1), r (m - k) * l k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hA, hC, Finset.sum_add_distrib]
  unfold constTerm
  omega

private theorem sum_le_of_weights {n : ℕ} (hn : 2 ≤ n) {l r W : ℕ → ℕ}
    (hrec : ∀ i, n / 2 + 1 ≤ i → i ≤ n - 1 →
      l i + r i = ∑ j ∈ Finset.Icc 1 (i - 1), l j * r (i - j))
    (hWn : W n = 1)
    (hWr : ∀ k, n / 2 + 1 ≤ k → k ≤ n - 1 →
      ∑ m ∈ Finset.Icc (k + 1) n, W m * r (m - k) ≤ W k)
    (hWl : ∀ k, n / 2 + 1 ≤ k → k ≤ n - 1 →
      ∑ m ∈ Finset.Icc (k + 1) n, W m * l (m - k) ≤ W k) :
    ∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j) ≤
      ∑ m ∈ Finset.Icc (n / 2 + 1) n, W m * constTerm (n / 2) l r m := by
  set h := n / 2
  let T : ℕ → ℕ := fun m => ∑ j ∈ Finset.Icc 1 (m - 1), l j * r (m - j)
  have hexpand :
      ∑ m ∈ Finset.Icc (h + 1) n, W m * T m =
        (∑ m ∈ Finset.Icc (h + 1) n, W m * constTerm h l r m) +
        ∑ m ∈ Finset.Icc (h + 1) n,
          ∑ k ∈ Finset.Icc (h + 1) (m - 1), (W m * r (m - k) * l k + W m * l (m - k) * r k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    dsimp only [T]
    rw [sum_split_half hm.1 hm.2, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hswap :
      ∑ m ∈ Finset.Icc (h + 1) n,
        ∑ k ∈ Finset.Icc (h + 1) (m - 1), (W m * r (m - k) * l k + W m * l (m - k) * r k) =
      ∑ k ∈ Finset.Icc (h + 1) (n - 1),
        ((∑ m ∈ Finset.Icc (k + 1) n, W m * r (m - k)) * l k +
         (∑ m ∈ Finset.Icc (k + 1) n, W m * l (m - k)) * r k) := by
    have h1 :
        ∑ m ∈ Finset.Icc (h + 1) n,
          ∑ k ∈ Finset.Icc (h + 1) (m - 1), (W m * r (m - k) * l k + W m * l (m - k) * r k) =
        ∑ m ∈ Finset.Icc (h + 1) n,
          ∑ k ∈ Finset.Icc (h + 1) (n - 1),
            if k < m then (W m * r (m - k) * l k + W m * l (m - k) * r k) else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc (h + 1) n).filter (fun m => k < m) = Finset.Icc (k + 1) n := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  have hle_tail :
      ∑ k ∈ Finset.Icc (h + 1) (n - 1),
        ((∑ m ∈ Finset.Icc (k + 1) n, W m * r (m - k)) * l k +
         (∑ m ∈ Finset.Icc (k + 1) n, W m * l (m - k)) * r k) ≤
      ∑ k ∈ Finset.Icc (h + 1) (n - 1), W k * T k := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hTk : T k = l k + r k := (hrec k hk.1 hk.2).symm
    rw [hTk, mul_add]
    exact Nat.add_le_add
      (Nat.mul_le_mul_right (l k) (hWr k hk.1 hk.2))
      (Nat.mul_le_mul_right (r k) (hWl k hk.1 hk.2))
  have hsplit_lhs :
      ∑ m ∈ Finset.Icc (h + 1) n, W m * T m =
        T n + ∑ k ∈ Finset.Icc (h + 1) (n - 1), W k * T k := by
    have hsplit_set : Finset.Icc (h + 1) n = insert n (Finset.Icc (h + 1) (n - 1)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hn_not_mem : n ∉ Finset.Icc (h + 1) (n - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit_set, Finset.sum_insert hn_not_mem, hWn, one_mul]
  have hcomb :
      T n + ∑ k ∈ Finset.Icc (h + 1) (n - 1), W k * T k ≤
        (∑ m ∈ Finset.Icc (h + 1) n, W m * constTerm h l r m) +
        ∑ k ∈ Finset.Icc (h + 1) (n - 1), W k * T k := by
    rw [← hsplit_lhs, hexpand, hswap]
    exact Nat.add_le_add_left hle_tail _
  exact Nat.le_of_add_le_add_right hcomb

/-! ## Part 2: Concrete-literal certificate tree verifier -/

private def dotProd : List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys => x * y + dotProd xs ys
  | _, _ => 0

private theorem dotProd_eq_sum (xs ys : List ℕ) (h : xs.length ≤ ys.length) :
    dotProd xs ys = ∑ t ∈ Finset.range xs.length, xs[t]! * ys[t]! := by
  induction xs generalizing ys with
  | nil => simp [dotProd]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [dotProd, List.length_cons] at h ⊢
      rw [Finset.sum_range_succ', ih ys (by omega)]
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
      omega

private def validWeights (lsFwd rsFwd : List ℕ) : List ℕ → Bool
  | [] => false
  | [w] => Nat.beq w 1
  | w :: ws =>
    Nat.ble (dotProd ws rsFwd) w &&
    Nat.ble (dotProd ws lsFwd) w &&
    validWeights lsFwd rsFwd ws

private theorem validWeights_spec (lsFwd rsFwd : List ℕ) :
    ∀ (ws : List ℕ), validWeights lsFwd rsFwd ws = true →
      ws.length ≥ 1 ∧
      ws[ws.length - 1]! = 1 ∧
      (∀ t, t + 1 < ws.length →
        dotProd (ws.drop (t + 1)) rsFwd ≤ ws[t]! ∧
        dotProd (ws.drop (t + 1)) lsFwd ≤ ws[t]!) := by
  intro ws
  induction ws with
  | nil => simp [validWeights]
  | cons w ws ih =>
    cases ws with
    | nil =>
      intro h
      simp only [validWeights, Nat.beq_eq] at h
      refine ⟨by simp, by simp [h], fun t ht => by simp at ht⟩
    | cons w2 ws2 =>
      intro h
      simp only [validWeights, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨_, hlast, hstep⟩ := ih h.2
      refine ⟨by simp, ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_sub_cancel] at hlast ⊢
        simpa [List.getElem!_cons_succ] using hlast
      · intro t ht
        cases t with
        | zero =>
          simp only [List.drop_succ_cons, List.drop_zero, List.getElem!_cons_zero]
          exact ⟨h.1.1, h.1.2⟩
        | succ t =>
          have ht' : t + 1 < (w2 :: ws2).length := by simp only [List.length_cons] at ht ⊢; omega
          have := hstep t ht'
          simpa [List.drop_succ_cons, List.getElem!_cons_succ] using this

private def dpAccum : List ℕ → List ℕ → List ℕ → ℕ
  | w :: ws, lsCur, rsRev => w * dotProd lsCur rsRev + dpAccum ws lsCur.tail rsRev
  | [], _, _ => 0

private theorem dpAccum_eq_sum (ws lsCur rsRev : List ℕ) :
    dpAccum ws lsCur rsRev =
      ∑ t ∈ Finset.range ws.length, ws[t]! * dotProd (lsCur.drop t) rsRev := by
  induction ws generalizing lsCur with
  | nil => simp [dpAccum]
  | cons w ws ih =>
    simp only [dpAccum, List.length_cons]
    rw [Finset.sum_range_succ', ih lsCur.tail]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.drop_zero]
    have htail : ∀ t, lsCur.tail.drop t = lsCur.drop (t + 1) := by
      intro t; cases lsCur <;> simp
    simp_rw [htail]
    omega

private def checkLeaf (n bound : ℕ) (lsFwd rsFwd rsRev ws : List ℕ) : Bool :=
  Nat.beq ws.length (n - n / 2) &&
  validWeights lsFwd rsFwd ws &&
  Nat.ble (dpAccum ws lsFwd rsRev) bound

private theorem leaf_bound_of_checkLeaf {n bound : ℕ} (hn : 2 ≤ n) {l r : ℕ → ℕ}
    (hrec : ∀ i, n / 2 + 1 ≤ i → i ≤ n - 1 →
      l i + r i = ∑ j ∈ Finset.Icc 1 (i - 1), l j * r (i - j))
    (lsFwd rsFwd rsRev ws : List ℕ)
    (hls : lsFwd.length = n / 2) (hrs : rsFwd.length = n / 2) (hrsRev : rsRev.length = n / 2)
    (hl_eq : ∀ j, j < n / 2 → lsFwd[j]! = l (j + 1))
    (hr_eq : ∀ j, j < n / 2 → rsFwd[j]! = r (j + 1))
    (hrRev_eq : ∀ j, j < n / 2 → rsRev[j]! = r (n / 2 - j))
    (hcheck : checkLeaf n bound lsFwd rsFwd rsRev ws = true) :
    ∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j) ≤ bound := by
  simp only [checkLeaf, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hcheck
  obtain ⟨⟨hws_len, hvalid⟩, haccum⟩ := hcheck
  obtain ⟨_, hlast, hstep⟩ := validWeights_spec lsFwd rsFwd ws hvalid
  let W : ℕ → ℕ := fun m => ws[m - (n / 2 + 1)]!
  have hWn : W n = 1 := by
    dsimp [W]
    have hidx : n - (n / 2 + 1) = ws.length - 1 := by omega
    rw [hidx]; exact hlast
  have hWr : ∀ k, n / 2 + 1 ≤ k → k ≤ n - 1 →
      ∑ m ∈ Finset.Icc (k + 1) n, W m * r (m - k) ≤ W k := by
    intro k hk1 hk2
    have ht : k - (n / 2 + 1) + 1 < ws.length := by omega
    have hle := (hstep (k - (n / 2 + 1)) ht).1
    have hdrop_len : (ws.drop (k - (n / 2 + 1) + 1)).length = n - k := by simp [hws_len]; omega
    rw [dotProd_eq_sum _ _ (by omega), hdrop_len] at hle
    have hsum_eq : ∑ t ∈ Finset.range (n - k),
        (ws.drop (k - (n / 2 + 1) + 1))[t]! * rsFwd[t]! =
        ∑ m ∈ Finset.Icc (k + 1) n, W m * r (m - k) := by
      refine Finset.sum_bij (fun t _ => k + 1 + t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
      · intro t1 _ t2 _ heq; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - (k + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro t ht
        rw [Finset.mem_range] at ht
        have h1 : t < (ws.drop (k - (n / 2 + 1) + 1)).length := by omega
        have h2 : k - (n / 2 + 1) + 1 + t < ws.length := by omega
        have hget : (ws.drop (k - (n / 2 + 1) + 1))[t]! = ws[k - (n / 2 + 1) + 1 + t]! := by
          rw [getElem!_pos (c := ws.drop (k - (n / 2 + 1) + 1)) t h1,
              getElem!_pos (c := ws) (k - (n / 2 + 1) + 1 + t) h2, List.getElem_drop]
        rw [hget, hr_eq t (by omega)]
        dsimp [W]
        have hi1 : k - (n / 2 + 1) + 1 + t = k + 1 + t - (n / 2 + 1) := by omega
        have hi2 : t + 1 = k + 1 + t - k := by omega
        rw [hi1, hi2]
    rw [← hsum_eq]; exact hle
  have hWl : ∀ k, n / 2 + 1 ≤ k → k ≤ n - 1 →
      ∑ m ∈ Finset.Icc (k + 1) n, W m * l (m - k) ≤ W k := by
    intro k hk1 hk2
    have ht : k - (n / 2 + 1) + 1 < ws.length := by omega
    have hle := (hstep (k - (n / 2 + 1)) ht).2
    have hdrop_len : (ws.drop (k - (n / 2 + 1) + 1)).length = n - k := by simp [hws_len]; omega
    rw [dotProd_eq_sum _ _ (by omega), hdrop_len] at hle
    have hsum_eq : ∑ t ∈ Finset.range (n - k),
        (ws.drop (k - (n / 2 + 1) + 1))[t]! * lsFwd[t]! =
        ∑ m ∈ Finset.Icc (k + 1) n, W m * l (m - k) := by
      refine Finset.sum_bij (fun t _ => k + 1 + t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
      · intro t1 _ t2 _ heq; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - (k + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro t ht
        rw [Finset.mem_range] at ht
        have h1 : t < (ws.drop (k - (n / 2 + 1) + 1)).length := by omega
        have h2 : k - (n / 2 + 1) + 1 + t < ws.length := by omega
        have hget : (ws.drop (k - (n / 2 + 1) + 1))[t]! = ws[k - (n / 2 + 1) + 1 + t]! := by
          rw [getElem!_pos (c := ws.drop (k - (n / 2 + 1) + 1)) t h1,
              getElem!_pos (c := ws) (k - (n / 2 + 1) + 1 + t) h2, List.getElem_drop]
        rw [hget, hl_eq t (by omega)]
        dsimp [W]
        have hi1 : k - (n / 2 + 1) + 1 + t = k + 1 + t - (n / 2 + 1) := by omega
        have hi2 : t + 1 = k + 1 + t - k := by omega
        rw [hi1, hi2]
    rw [← hsum_eq]; exact hle
  have hdp := sum_le_of_weights hn hrec hWn hWr hWl
  have heval : dpAccum ws lsFwd rsRev =
      ∑ m ∈ Finset.Icc (n / 2 + 1) n, W m * constTerm (n / 2) l r m := by
    rw [dpAccum_eq_sum, hws_len]
    refine Finset.sum_bij (fun t _ => n / 2 + 1 + t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
    · intro t1 _ t2 _ heq; omega
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨m - (n / 2 + 1), Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      rw [Finset.mem_range] at ht
      dsimp [W]
      have hidx : n / 2 + 1 + t - (n / 2 + 1) = t := by omega
      rw [hidx]
      congr 1
      have hdrop_len : (lsFwd.drop t).length = n / 2 - t := by simp [hls]
      rw [dotProd_eq_sum _ _ (by omega), hdrop_len]
      unfold constTerm
      have hsub_m : n / 2 + 1 + t - n / 2 = t + 1 := by omega
      rw [hsub_m]
      refine Finset.sum_bij (fun s _ => t + 1 + s) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
      · intro s1 _ s2 _ heq; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - (t + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs
        rw [Finset.mem_range] at hs
        have h1 : s < (lsFwd.drop t).length := by omega
        have h2 : t + s < lsFwd.length := by omega
        have hget : (lsFwd.drop t)[s]! = lsFwd[t + s]! := by
          rw [getElem!_pos (c := lsFwd.drop t) s h1,
              getElem!_pos (c := lsFwd) (t + s) h2, List.getElem_drop]
        rw [hget, hl_eq (t + s) (by omega), hrRev_eq s (by omega)]
        have hi1 : t + s + 1 = t + 1 + s := by omega
        have hi2 : n / 2 - s = n / 2 + 1 + t - (t + 1 + s) := by omega
        rw [hi1, hi2]
  omega

/-- Certificate tree storing concrete `T` sums at internal nodes and weight witnesses at leaves. -/
private inductive CertTree
  | leaf (ws : List ℕ)
  | node (T : ℕ) (children : List CertTree)

private def checkKidsClean (f : ℕ → ℕ → CertTree → Bool) : ℕ → ℕ → List CertTree → Bool
  | li, 0, [c] => f li 0 c
  | li, ri + 1, c :: cs => f li (ri + 1) c && checkKidsClean f (li + 1) ri cs
  | _, _, _ => false

private theorem checkKidsClean_spec (f : ℕ → ℕ → CertTree → Bool) :
    ∀ (ri li : ℕ) (cs : List CertTree),
      checkKidsClean f li ri cs = true →
      ∀ x, li ≤ x → x ≤ li + ri → ∃ c, f x (li + ri - x) c = true := by
  intro ri
  induction ri with
  | zero =>
    intro li cs h x hx1 hx2
    cases cs with
    | nil => simp [checkKidsClean] at h
    | cons c rest =>
      cases rest with
      | nil =>
        have hxeq : x = li := by omega
        subst hxeq
        simp only [Nat.add_zero, Nat.sub_self]
        exact ⟨c, h⟩
      | cons _ _ => simp [checkKidsClean] at h
  | succ ri ih =>
    intro li cs h x hx1 hx2
    cases cs with
    | nil => simp [checkKidsClean] at h
    | cons c rest =>
      simp only [checkKidsClean, Bool.and_eq_true] at h
      by_cases hxeq : x = li
      · subst hxeq
        have hsub : x + (ri + 1) - x = ri + 1 := by omega
        rw [hsub]
        exact ⟨c, h.1⟩
      · have := ih (li + 1) rest h.2 x (by omega) (by omega)
        have hsub : li + 1 + ri - x = li + (ri + 1) - x := by omega
        rwa [hsub] at this

private def checkTree (n bound : ℕ) : ℕ → List ℕ → List ℕ → CertTree → Bool
  | 0, lsRev, rsRev, .leaf ws =>
    checkLeaf n bound lsRev.reverse rsRev.reverse rsRev ws
  | rem + 1, lsRev, rsRev, .node T kids =>
    Nat.beq T (dotProd lsRev.reverse rsRev) &&
    checkKidsClean (fun li ri c => checkTree n bound rem (li :: lsRev) (ri :: rsRev) c) 0 T kids
  | _, _, _, _ => false

private theorem checkTree_spec (n bound : ℕ) (hn : 2 ≤ n) (l r : ℕ → ℕ)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 →
      l i + r i = ∑ j ∈ Finset.Icc 1 (i - 1), l j * r (i - j)) :
    ∀ (rem : ℕ) (lsRev rsRev : List ℕ) (t : CertTree),
      lsRev.length + rem = n / 2 →
      rsRev.length = lsRev.length →
      1 ≤ lsRev.length →
      (∀ j, j < lsRev.length → lsRev[j]! = l (lsRev.length - j)) →
      (∀ j, j < rsRev.length → rsRev[j]! = r (rsRev.length - j)) →
      checkTree n bound rem lsRev rsRev t = true →
      ∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j) ≤ bound := by
  intro rem
  induction rem with
  | zero =>
    intro lsRev rsRev t hlen hreq _ hl_eq hr_eq hcheck
    cases t with
    | node _ _ => simp [checkTree] at hcheck
    | leaf ws =>
      simp only [checkTree] at hcheck
      have hls_len : lsRev.length = n / 2 := by omega
      have hrs_len : rsRev.length = n / 2 := by omega
      have hrev_l : ∀ j, j < n / 2 → lsRev.reverse[j]! = l (j + 1) := by
        intro j hj
        have h1 : j < lsRev.reverse.length := by simp [hls_len, hj]
        have h2 : lsRev.length - 1 - j < lsRev.length := by omega
        rw [getElem!_pos (c := lsRev.reverse) j h1, List.getElem_reverse,
            ← getElem!_pos (c := lsRev) (lsRev.length - 1 - j) h2,
            hl_eq (lsRev.length - 1 - j) h2]
        congr 1; omega
      have hrev_r : ∀ j, j < n / 2 → rsRev.reverse[j]! = r (j + 1) := by
        intro j hj
        have h1 : j < rsRev.reverse.length := by simp [hrs_len, hj]
        have h2 : rsRev.length - 1 - j < rsRev.length := by omega
        rw [getElem!_pos (c := rsRev.reverse) j h1, List.getElem_reverse,
            ← getElem!_pos (c := rsRev) (rsRev.length - 1 - j) h2,
            hr_eq (rsRev.length - 1 - j) h2]
        congr 1; omega
      have hrRev : ∀ j, j < n / 2 → rsRev[j]! = r (n / 2 - j) := by
        intro j hj
        have := hr_eq j (by omega)
        rwa [hrs_len] at this
      exact leaf_bound_of_checkLeaf hn (fun i hi1 hi2 => hrec i (by omega) hi2)
        lsRev.reverse rsRev.reverse rsRev ws
        (by simp [hls_len]) (by simp [hrs_len]) hrs_len hrev_l hrev_r hrRev hcheck
  | succ rem ih =>
    intro lsRev rsRev t hlen hreq hpos hl_eq hr_eq hcheck
    cases t with
    | leaf _ => simp [checkTree] at hcheck
    | node T kids =>
      simp only [checkTree, Bool.and_eq_true, Nat.beq_eq] at hcheck
      obtain ⟨hT_lit, hkids⟩ := hcheck
      set k := lsRev.length + 1
      have hk_lo : 2 ≤ k := by omega
      have hk_hi : k ≤ n - 1 := by omega
      have hT_eq : dotProd lsRev.reverse rsRev = ∑ j ∈ Finset.Icc 1 (k - 1), l j * r (k - j) := by
        rw [dotProd_eq_sum _ _ (by simp [hreq])]
        simp only [List.length_reverse]
        refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
        · intro s1 _ s2 _ heq; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro s hs
          rw [Finset.mem_range] at hs
          have h1 : s < lsRev.reverse.length := by simp [hs]
          have h2 : lsRev.length - 1 - s < lsRev.length := by omega
          have hl_s : lsRev.reverse[s]! = l (s + 1) := by
            rw [getElem!_pos (c := lsRev.reverse) s h1, List.getElem_reverse,
                ← getElem!_pos (c := lsRev) (lsRev.length - 1 - s) h2,
                hl_eq (lsRev.length - 1 - s) h2]
            congr 1; omega
          have hr_s : rsRev[s]! = r (k - (s + 1)) := by
            rw [hr_eq s (by omega)]; congr 1; omega
          rw [hl_s, hr_s]
      have hsum_k : l k + r k = T := by
        rw [hT_lit, hT_eq]; exact hrec k hk_lo hk_hi
      have hlk_le : l k ≤ 0 + T := by omega
      have hrk_eq : 0 + T - l k = r k := by omega
      obtain ⟨c, hnext⟩ := checkKidsClean_spec _ T 0 kids hkids (l k) (Nat.zero_le _) hlk_le
      rw [hrk_eq] at hnext
      refine ih (l k :: lsRev) (r k :: rsRev) c (by simp; omega) (by simp [hreq]) (by simp) ?_ ?_ hnext
      · intro j hj
        cases j with
        | zero => simp [k]
        | succ j =>
          simp only [List.getElem!_cons_succ, List.length_cons] at hj ⊢
          have hsub : lsRev.length + 1 - (j + 1) = lsRev.length - j := by omega
          rw [hsub]; exact hl_eq j (by omega)
      · intro j hj
        cases j with
        | zero => simp [k, hreq]
        | succ j =>
          simp only [List.getElem!_cons_succ, List.length_cons] at hj ⊢
          have hsub : rsRev.length + 1 - (j + 1) = rsRev.length - j := by omega
          rw [hsub]; exact hr_eq j (by omega)

private theorem swap_sum_eq (l r : ℕ → ℕ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (m - 1), r j * l (m - j) =
      ∑ j ∈ Finset.Icc 1 (m - 1), l j * r (m - j) := by
  refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Icc] at hj1 hj2; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨m - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_Icc] at hj
    have hsub : m - (m - j) = j := by omega
    rw [hsub, mul_comm]

private theorem upperBound_of_certTree (n bound : ℕ) (t : CertTree) (hn : 4 ≤ n)
    (hcheck : checkTree n bound (n / 2 - 2) [0, 1] [1, 1] t = true) : UpperBound n bound := by
  intro C hC
  by_cases hne : C.Nonempty
  · obtain ⟨l, r, hl1, hr1, hrec, hcard⟩ := exists_lr_decomposition (by omega) hC hne
    have h2 : l 2 + r 2 = 1 := by
      have := hrec 2 (by omega) (by omega)
      simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, hl1, hr1, mul_one] at this
      exact this
    suffices hwlog : ∀ l' r' : ℕ → ℕ,
        l' 1 = 1 → r' 1 = 1 → l' 2 = 0 → r' 2 = 1 →
        (∀ i, 2 ≤ i → i ≤ n - 1 → l' i + r' i = ∑ j ∈ Finset.Icc 1 (i - 1), l' j * r' (i - j)) →
        ∑ j ∈ Finset.Icc 1 (n - 1), l' j * r' (n - j) ≤ bound by
      by_cases hl2 : l 2 = 0
      · exact hcard.trans (hwlog l r hl1 hr1 hl2 (by omega) hrec)
      · have hl2_1 : l 2 = 1 := by omega
        have hr2_0 : r 2 = 0 := by omega
        have hrec_sw : ∀ i, 2 ≤ i → i ≤ n - 1 →
            r i + l i = ∑ j ∈ Finset.Icc 1 (i - 1), r j * l (i - j) := by
          intro i hi1 hi2; rw [add_comm, swap_sum_eq]; exact hrec i hi1 hi2
        have hsum_sw := hwlog r l hr1 hl1 hr2_0 hl2_1 hrec_sw
        rw [swap_sum_eq] at hsum_sw
        exact hcard.trans hsum_sw
    intro l' r' hl1' hr1' hl2' hr2' hrec'
    refine checkTree_spec n bound (by omega) l' r' hrec' (n / 2 - 2) [0, 1] [1, 1] t
      (by simp; omega) rfl (by simp) ?_ ?_ hcheck
    · intro j hj
      simp only [List.length_cons, List.length_nil] at hj ⊢
      match j with
      | 0 => simp [hl2']
      | 1 => simp [hl1']
      | j + 2 => omega
    · intro j hj
      simp only [List.length_cons, List.length_nil] at hj ⊢
      match j with
      | 0 => simp [hr2']
      | 1 => simp [hr1']
      | j + 2 => omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ## Part 3: Certified exact upper bounds for `n = 11..17` -/

private def certTree_11 : CertTree :=
  .node 1 [.node 1 [.node 1 [.leaf [16,8,4,2,1,1],.leaf [15,8,4,2,1,1]],.node 1 [.leaf [14,7,4,2,1,1],.leaf [13,7,4,2,1,1]]],.node 1 [.node 2 [.leaf [12,6,3,2,1,1],.leaf [11,6,3,2,1,1],.leaf [10,6,3,2,1,1]],.node 2 [.leaf [10,5,3,2,1,1],.leaf [9,5,3,2,1,1],.leaf [10,5,3,2,1,1]]]]

public theorem upperBound_11 : UpperBound 11 44 :=
  upperBound_of_certTree 11 44 certTree_11 (by omega) (by decide)

private def certTree_12 : CertTree :=
  .node 1 [.node 1 [.node 1 [.node 1 [.leaf [16,8,4,2,1,1],.leaf [16,8,4,2,1,1]],.node 1 [.leaf [15,8,4,2,1,1],.leaf [15,8,4,2,1,1]]],.node 1 [.node 2 [.leaf [14,7,4,2,1,1],.leaf [14,7,4,2,1,1],.leaf [14,7,4,2,1,1]],.node 2 [.leaf [13,7,4,2,1,1],.leaf [13,7,4,2,1,1],.leaf [13,7,4,2,1,1]]]],.node 1 [.node 2 [.node 2 [.leaf [12,6,3,2,1,1],.leaf [12,6,3,2,1,1],.leaf [12,6,3,2,1,1]],.node 2 [.leaf [11,6,3,2,1,1],.leaf [11,6,3,2,1,1],.leaf [11,6,3,2,1,1]],.node 2 [.leaf [10,6,3,2,1,1],.leaf [10,6,3,2,1,1],.leaf [10,6,3,2,1,1]]],.node 2 [.node 3 [.leaf [10,5,3,2,1,1],.leaf [10,5,3,2,1,1],.leaf [10,5,3,2,1,1],.leaf [10,5,3,2,1,1]],.node 3 [.leaf [9,5,3,2,1,1],.leaf [9,5,3,2,1,1],.leaf [9,5,3,2,1,1],.leaf [9,5,3,2,1,1]],.node 3 [.leaf [10,5,3,2,1,1],.leaf [10,5,3,2,1,1],.leaf [10,5,3,2,1,1],.leaf [10,5,3,2,1,1]]]]]

public theorem upperBound_12 : UpperBound 12 81 :=
  upperBound_of_certTree 12 81 certTree_12 (by omega) (by decide)

private def certTree_13 : CertTree :=
  .node 1 [.node 1 [.node 1 [.node 1 [.leaf [32,16,8,4,2,1,1],.leaf [31,16,8,4,2,1,1]],.node 1 [.leaf [30,15,8,4,2,1,1],.leaf [29,15,8,4,2,1,1]]],.node 1 [.node 2 [.leaf [28,14,7,4,2,1,1],.leaf [27,14,7,4,2,1,1],.leaf [26,14,7,4,2,1,1]],.node 2 [.leaf [26,13,7,4,2,1,1],.leaf [25,13,7,4,2,1,1],.leaf [24,13,7,4,2,1,1]]]],.node 1 [.node 2 [.node 2 [.leaf [24,12,6,3,2,1,1],.leaf [23,12,6,3,2,1,1],.leaf [22,12,6,3,2,1,1]],.node 2 [.leaf [22,11,6,3,2,1,1],.leaf [21,11,6,3,2,1,1],.leaf [20,11,6,3,2,1,1]],.node 2 [.leaf [20,10,6,3,2,1,1],.leaf [19,10,6,3,2,1,1],.leaf [18,10,6,3,2,1,1]]],.node 2 [.node 3 [.leaf [20,10,5,3,2,1,1],.leaf [19,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1]],.node 3 [.leaf [18,9,5,3,2,1,1],.leaf [17,9,5,3,2,1,1],.leaf [17,9,5,3,2,1,1],.leaf [18,9,5,3,2,1,1]],.node 3 [.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [19,10,5,3,2,1,1],.leaf [20,10,5,3,2,1,1]]]]]

public theorem upperBound_13 : UpperBound 13 149 :=
  upperBound_of_certTree 13 149 certTree_13 (by omega) (by decide)

private def certTree_14 : CertTree :=
  .node 1 [.node 1 [.node 1 [.node 1 [.node 1 [.leaf [32,16,8,4,2,1,1],.leaf [32,16,8,4,2,1,1]],.node 1 [.leaf [31,16,8,4,2,1,1],.leaf [31,16,8,4,2,1,1]]],.node 1 [.node 2 [.leaf [30,15,8,4,2,1,1],.leaf [30,15,8,4,2,1,1],.leaf [30,15,8,4,2,1,1]],.node 2 [.leaf [29,15,8,4,2,1,1],.leaf [29,15,8,4,2,1,1],.leaf [29,15,8,4,2,1,1]]]],.node 1 [.node 2 [.node 3 [.leaf [28,14,7,4,2,1,1],.leaf [28,14,7,4,2,1,1],.leaf [28,14,7,4,2,1,1],.leaf [28,14,7,4,2,1,1]],.node 3 [.leaf [27,14,7,4,2,1,1],.leaf [27,14,7,4,2,1,1],.leaf [27,14,7,4,2,1,1],.leaf [27,14,7,4,2,1,1]],.node 3 [.leaf [26,14,7,4,2,1,1],.leaf [26,14,7,4,2,1,1],.leaf [26,14,7,4,2,1,1],.leaf [26,14,7,4,2,1,1]]],.node 2 [.node 4 [.leaf [26,13,7,4,2,1,1],.leaf [26,13,7,4,2,1,1],.leaf [26,13,7,4,2,1,1],.leaf [26,13,7,4,2,1,1],.leaf [26,13,7,4,2,1,1]],.node 4 [.leaf [25,13,7,4,2,1,1],.leaf [25,13,7,4,2,1,1],.leaf [25,13,7,4,2,1,1],.leaf [25,13,7,4,2,1,1],.leaf [25,13,7,4,2,1,1]],.node 4 [.leaf [24,13,7,4,2,1,1],.leaf [24,13,7,4,2,1,1],.leaf [24,13,7,4,2,1,1],.leaf [24,13,7,4,2,1,1],.leaf [24,13,7,4,2,1,1]]]]],.node 1 [.node 2 [.node 2 [.node 3 [.leaf [24,12,6,3,2,1,1],.leaf [24,12,6,3,2,1,1],.leaf [24,12,6,3,2,1,1],.leaf [24,12,6,3,2,1,1]],.node 3 [.leaf [23,12,6,3,2,1,1],.leaf [23,12,6,3,2,1,1],.leaf [23,12,6,3,2,1,1],.leaf [23,12,6,3,2,1,1]],.node 3 [.leaf [22,12,6,3,2,1,1],.leaf [22,12,6,3,2,1,1],.leaf [22,12,6,3,2,1,1],.leaf [22,12,6,3,2,1,1]]],.node 2 [.node 4 [.leaf [22,11,6,3,2,1,1],.leaf [22,11,6,3,2,1,1],.leaf [22,11,6,3,2,1,1],.leaf [22,11,6,3,2,1,1],.leaf [22,11,6,3,2,1,1]],.node 4 [.leaf [21,11,6,3,2,1,1],.leaf [21,11,6,3,2,1,1],.leaf [21,11,6,3,2,1,1],.leaf [21,11,6,3,2,1,1],.leaf [21,11,6,3,2,1,1]],.node 4 [.leaf [20,11,6,3,2,1,1],.leaf [20,11,6,3,2,1,1],.leaf [20,11,6,3,2,1,1],.leaf [20,11,6,3,2,1,1],.leaf [20,11,6,3,2,1,1]]],.node 2 [.node 5 [.leaf [20,10,6,3,2,1,1],.leaf [20,10,6,3,2,1,1],.leaf [20,10,6,3,2,1,1],.leaf [20,10,6,3,2,1,1],.leaf [20,10,6,3,2,1,1],.leaf [20,10,6,3,2,1,1]],.node 5 [.leaf [19,10,6,3,2,1,1],.leaf [19,10,6,3,2,1,1],.leaf [19,10,6,3,2,1,1],.leaf [19,10,6,3,2,1,1],.leaf [19,10,6,3,2,1,1],.leaf [19,10,6,3,2,1,1]],.node 5 [.leaf [18,10,6,3,2,1,1],.leaf [18,10,6,3,2,1,1],.leaf [18,10,6,3,2,1,1],.leaf [18,10,6,3,2,1,1],.leaf [18,10,6,3,2,1,1],.leaf [18,10,6,3,2,1,1]]]],.node 2 [.node 3 [.node 3 [.leaf [20,10,5,3,2,1,1],.leaf [20,10,5,3,2,1,1],.leaf [20,10,5,3,2,1,1],.leaf [20,10,5,3,2,1,1]],.node 3 [.leaf [19,10,5,3,2,1,1],.leaf [19,10,5,3,2,1,1],.leaf [19,10,5,3,2,1,1],.leaf [19,10,5,3,2,1,1]],.node 3 [.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1]],.node 3 [.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1]]],.node 3 [.node 4 [.leaf [18,9,5,3,2,1,1],.leaf [18,9,5,3,2,1,1],.leaf [18,9,5,3,2,1,1],.leaf [18,9,5,3,2,1,1],.leaf [18,9,5,3,2,1,1]],.node 4 [.leaf [17,9,5,3,2,1,1],.leaf [17,9,5,3,2,1,1],.leaf [17,9,5,3,2,1,1],.leaf [17,9,5,3,2,1,1],.leaf [17,9,5,3,2,1,1]],.node 4 [.leaf [17,9,5,3,2,1,1],.leaf [17,9,5,3,2,1,1],.leaf [17,9,5,3,2,1,1],.leaf [17,9,5,3,2,1,1],.leaf [17,9,5,3,2,1,1]],.node 4 [.leaf [18,9,5,3,2,1,1],.leaf [18,9,5,3,2,1,1],.leaf [18,9,5,3,2,1,1],.leaf [18,9,5,3,2,1,1],.leaf [18,9,5,3,2,1,1]]],.node 3 [.node 5 [.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1]],.node 5 [.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1],.leaf [18,10,5,3,2,1,1]],.node 5 [.leaf [19,10,5,3,2,1,1],.leaf [19,10,5,3,2,1,1],.leaf [19,10,5,3,2,1,1],.leaf [19,10,5,3,2,1,1],.leaf [19,10,5,3,2,1,1],.leaf [19,10,5,3,2,1,1]],.node 5 [.leaf [20,10,5,3,2,1,1],.leaf [20,10,5,3,2,1,1],.leaf [20,10,5,3,2,1,1],.leaf [20,10,5,3,2,1,1],.leaf [20,10,5,3,2,1,1],.leaf [20,10,5,3,2,1,1]]]]]]

public theorem upperBound_14 : UpperBound 14 274 :=
  upperBound_of_certTree 14 274 certTree_14 (by omega) (by decide)

private def certTree_15 : CertTree :=
  .node 1 [.node 1 [.node 1 [.node 1 [.node 1 [.leaf [64,32,16,8,4,2,1,1],.leaf [63,32,16,8,4,2,1,1]],.node 1 [.leaf [62,31,16,8,4,2,1,1],.leaf [61,31,16,8,4,2,1,1]]],.node 1 [.node 2 [.leaf [60,30,15,8,4,2,1,1],.leaf [59,30,15,8,4,2,1,1],.leaf [58,30,15,8,4,2,1,1]],.node 2 [.leaf [58,29,15,8,4,2,1,1],.leaf [57,29,15,8,4,2,1,1],.leaf [56,29,15,8,4,2,1,1]]]],.node 1 [.node 2 [.node 3 [.leaf [56,28,14,7,4,2,1,1],.leaf [55,28,14,7,4,2,1,1],.leaf [54,28,14,7,4,2,1,1],.leaf [53,28,14,7,4,2,1,1]],.node 3 [.leaf [54,27,14,7,4,2,1,1],.leaf [53,27,14,7,4,2,1,1],.leaf [52,27,14,7,4,2,1,1],.leaf [51,27,14,7,4,2,1,1]],.node 3 [.leaf [52,26,14,7,4,2,1,1],.leaf [51,26,14,7,4,2,1,1],.leaf [50,26,14,7,4,2,1,1],.leaf [49,26,14,7,4,2,1,1]]],.node 2 [.node 4 [.leaf [52,26,13,7,4,2,1,1],.leaf [51,26,13,7,4,2,1,1],.leaf [50,26,13,7,4,2,1,1],.leaf [49,26,13,7,4,2,1,1],.leaf [48,26,13,7,4,2,1,1]],.node 4 [.leaf [50,25,13,7,4,2,1,1],.leaf [49,25,13,7,4,2,1,1],.leaf [48,25,13,7,4,2,1,1],.leaf [47,25,13,7,4,2,1,1],.leaf [46,25,13,7,4,2,1,1]],.node 4 [.leaf [48,24,13,7,4,2,1,1],.leaf [47,24,13,7,4,2,1,1],.leaf [46,24,13,7,4,2,1,1],.leaf [45,24,13,7,4,2,1,1],.leaf [44,24,13,7,4,2,1,1]]]]],.node 1 [.node 2 [.node 2 [.node 3 [.leaf [48,24,12,6,3,2,1,1],.leaf [47,24,12,6,3,2,1,1],.leaf [46,24,12,6,3,2,1,1],.leaf [45,24,12,6,3,2,1,1]],.node 3 [.leaf [46,23,12,6,3,2,1,1],.leaf [45,23,12,6,3,2,1,1],.leaf [44,23,12,6,3,2,1,1],.leaf [43,23,12,6,3,2,1,1]],.node 3 [.leaf [44,22,12,6,3,2,1,1],.leaf [43,22,12,6,3,2,1,1],.leaf [42,22,12,6,3,2,1,1],.leaf [41,22,12,6,3,2,1,1]]],.node 2 [.node 4 [.leaf [44,22,11,6,3,2,1,1],.leaf [43,22,11,6,3,2,1,1],.leaf [42,22,11,6,3,2,1,1],.leaf [41,22,11,6,3,2,1,1],.leaf [40,22,11,6,3,2,1,1]],.node 4 [.leaf [42,21,11,6,3,2,1,1],.leaf [41,21,11,6,3,2,1,1],.leaf [40,21,11,6,3,2,1,1],.leaf [39,21,11,6,3,2,1,1],.leaf [38,21,11,6,3,2,1,1]],.node 4 [.leaf [40,20,11,6,3,2,1,1],.leaf [39,20,11,6,3,2,1,1],.leaf [38,20,11,6,3,2,1,1],.leaf [37,20,11,6,3,2,1,1],.leaf [36,20,11,6,3,2,1,1]]],.node 2 [.node 5 [.leaf [40,20,10,6,3,2,1,1],.leaf [39,20,10,6,3,2,1,1],.leaf [38,20,10,6,3,2,1,1],.leaf [37,20,10,6,3,2,1,1],.leaf [36,20,10,6,3,2,1,1],.leaf [35,20,10,6,3,2,1,1]],.node 5 [.leaf [38,19,10,6,3,2,1,1],.leaf [37,19,10,6,3,2,1,1],.leaf [36,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [34,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1]],.node 5 [.leaf [36,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [33,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1]]]],.node 2 [.node 3 [.node 3 [.leaf [40,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1]],.node 3 [.leaf [38,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1]],.node 3 [.leaf [36,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1]],.node 3 [.leaf [35,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [32,18,10,5,3,2,1,1]]],.node 3 [.node 4 [.leaf [36,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1]],.node 4 [.leaf [34,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1]],.node 4 [.leaf [33,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1]],.node 4 [.leaf [33,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1]]],.node 3 [.node 5 [.leaf [36,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1]],.node 5 [.leaf [35,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1]],.node 5 [.leaf [35,19,10,5,3,2,1,1],.leaf [34,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1]],.node 5 [.leaf [35,20,10,5,3,2,1,1],.leaf [36,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1]]]]]]

public theorem upperBound_15 : UpperBound 15 504 :=
  upperBound_of_certTree 15 504 certTree_15 (by omega) (by decide)

private def certTree_16 : CertTree :=
  .node 1 [.node 1 [.node 1 [.node 1 [.node 1 [.node 1 [.leaf [64,32,16,8,4,2,1,1],.leaf [64,32,16,8,4,2,1,1]],.node 1 [.leaf [63,32,16,8,4,2,1,1],.leaf [63,32,16,8,4,2,1,1]]],.node 1 [.node 2 [.leaf [62,31,16,8,4,2,1,1],.leaf [62,31,16,8,4,2,1,1],.leaf [62,31,16,8,4,2,1,1]],.node 2 [.leaf [61,31,16,8,4,2,1,1],.leaf [61,31,16,8,4,2,1,1],.leaf [61,31,16,8,4,2,1,1]]]],.node 1 [.node 2 [.node 3 [.leaf [60,30,15,8,4,2,1,1],.leaf [60,30,15,8,4,2,1,1],.leaf [60,30,15,8,4,2,1,1],.leaf [60,30,15,8,4,2,1,1]],.node 3 [.leaf [59,30,15,8,4,2,1,1],.leaf [59,30,15,8,4,2,1,1],.leaf [59,30,15,8,4,2,1,1],.leaf [59,30,15,8,4,2,1,1]],.node 3 [.leaf [58,30,15,8,4,2,1,1],.leaf [58,30,15,8,4,2,1,1],.leaf [58,30,15,8,4,2,1,1],.leaf [58,30,15,8,4,2,1,1]]],.node 2 [.node 4 [.leaf [58,29,15,8,4,2,1,1],.leaf [58,29,15,8,4,2,1,1],.leaf [58,29,15,8,4,2,1,1],.leaf [58,29,15,8,4,2,1,1],.leaf [58,29,15,8,4,2,1,1]],.node 4 [.leaf [57,29,15,8,4,2,1,1],.leaf [57,29,15,8,4,2,1,1],.leaf [57,29,15,8,4,2,1,1],.leaf [57,29,15,8,4,2,1,1],.leaf [57,29,15,8,4,2,1,1]],.node 4 [.leaf [56,29,15,8,4,2,1,1],.leaf [56,29,15,8,4,2,1,1],.leaf [56,29,15,8,4,2,1,1],.leaf [56,29,15,8,4,2,1,1],.leaf [56,29,15,8,4,2,1,1]]]]],.node 1 [.node 2 [.node 3 [.node 3 [.leaf [56,28,14,7,4,2,1,1],.leaf [56,28,14,7,4,2,1,1],.leaf [56,28,14,7,4,2,1,1],.leaf [56,28,14,7,4,2,1,1]],.node 3 [.leaf [55,28,14,7,4,2,1,1],.leaf [55,28,14,7,4,2,1,1],.leaf [55,28,14,7,4,2,1,1],.leaf [55,28,14,7,4,2,1,1]],.node 3 [.leaf [54,28,14,7,4,2,1,1],.leaf [54,28,14,7,4,2,1,1],.leaf [54,28,14,7,4,2,1,1],.leaf [54,28,14,7,4,2,1,1]],.node 3 [.leaf [53,28,14,7,4,2,1,1],.leaf [53,28,14,7,4,2,1,1],.leaf [53,28,14,7,4,2,1,1],.leaf [53,28,14,7,4,2,1,1]]],.node 3 [.node 4 [.leaf [54,27,14,7,4,2,1,1],.leaf [54,27,14,7,4,2,1,1],.leaf [54,27,14,7,4,2,1,1],.leaf [54,27,14,7,4,2,1,1],.leaf [54,27,14,7,4,2,1,1]],.node 4 [.leaf [53,27,14,7,4,2,1,1],.leaf [53,27,14,7,4,2,1,1],.leaf [53,27,14,7,4,2,1,1],.leaf [53,27,14,7,4,2,1,1],.leaf [53,27,14,7,4,2,1,1]],.node 4 [.leaf [52,27,14,7,4,2,1,1],.leaf [52,27,14,7,4,2,1,1],.leaf [52,27,14,7,4,2,1,1],.leaf [52,27,14,7,4,2,1,1],.leaf [52,27,14,7,4,2,1,1]],.node 4 [.leaf [51,27,14,7,4,2,1,1],.leaf [51,27,14,7,4,2,1,1],.leaf [51,27,14,7,4,2,1,1],.leaf [51,27,14,7,4,2,1,1],.leaf [51,27,14,7,4,2,1,1]]],.node 3 [.node 5 [.leaf [52,26,14,7,4,2,1,1],.leaf [52,26,14,7,4,2,1,1],.leaf [52,26,14,7,4,2,1,1],.leaf [52,26,14,7,4,2,1,1],.leaf [52,26,14,7,4,2,1,1],.leaf [52,26,14,7,4,2,1,1]],.node 5 [.leaf [51,26,14,7,4,2,1,1],.leaf [51,26,14,7,4,2,1,1],.leaf [51,26,14,7,4,2,1,1],.leaf [51,26,14,7,4,2,1,1],.leaf [51,26,14,7,4,2,1,1],.leaf [51,26,14,7,4,2,1,1]],.node 5 [.leaf [50,26,14,7,4,2,1,1],.leaf [50,26,14,7,4,2,1,1],.leaf [50,26,14,7,4,2,1,1],.leaf [50,26,14,7,4,2,1,1],.leaf [50,26,14,7,4,2,1,1],.leaf [50,26,14,7,4,2,1,1]],.node 5 [.leaf [49,26,14,7,4,2,1,1],.leaf [49,26,14,7,4,2,1,1],.leaf [49,26,14,7,4,2,1,1],.leaf [49,26,14,7,4,2,1,1],.leaf [49,26,14,7,4,2,1,1],.leaf [49,26,14,7,4,2,1,1]]]],.node 2 [.node 4 [.node 5 [.leaf [52,26,13,7,4,2,1,1],.leaf [52,26,13,7,4,2,1,1],.leaf [52,26,13,7,4,2,1,1],.leaf [52,26,13,7,4,2,1,1],.leaf [52,26,13,7,4,2,1,1],.leaf [52,26,13,7,4,2,1,1]],.node 5 [.leaf [51,26,13,7,4,2,1,1],.leaf [51,26,13,7,4,2,1,1],.leaf [51,26,13,7,4,2,1,1],.leaf [51,26,13,7,4,2,1,1],.leaf [51,26,13,7,4,2,1,1],.leaf [51,26,13,7,4,2,1,1]],.node 5 [.leaf [50,26,13,7,4,2,1,1],.leaf [50,26,13,7,4,2,1,1],.leaf [50,26,13,7,4,2,1,1],.leaf [50,26,13,7,4,2,1,1],.leaf [50,26,13,7,4,2,1,1],.leaf [50,26,13,7,4,2,1,1]],.node 5 [.leaf [49,26,13,7,4,2,1,1],.leaf [49,26,13,7,4,2,1,1],.leaf [49,26,13,7,4,2,1,1],.leaf [49,26,13,7,4,2,1,1],.leaf [49,26,13,7,4,2,1,1],.leaf [49,26,13,7,4,2,1,1]],.node 5 [.leaf [48,26,13,7,4,2,1,1],.leaf [48,26,13,7,4,2,1,1],.leaf [48,26,13,7,4,2,1,1],.leaf [48,26,13,7,4,2,1,1],.leaf [48,26,13,7,4,2,1,1],.leaf [48,26,13,7,4,2,1,1]]],.node 4 [.node 6 [.leaf [50,25,13,7,4,2,1,1],.leaf [50,25,13,7,4,2,1,1],.leaf [50,25,13,7,4,2,1,1],.leaf [50,25,13,7,4,2,1,1],.leaf [50,25,13,7,4,2,1,1],.leaf [50,25,13,7,4,2,1,1],.leaf [50,25,13,7,4,2,1,1]],.node 6 [.leaf [49,25,13,7,4,2,1,1],.leaf [49,25,13,7,4,2,1,1],.leaf [49,25,13,7,4,2,1,1],.leaf [49,25,13,7,4,2,1,1],.leaf [49,25,13,7,4,2,1,1],.leaf [49,25,13,7,4,2,1,1],.leaf [49,25,13,7,4,2,1,1]],.node 6 [.leaf [48,25,13,7,4,2,1,1],.leaf [48,25,13,7,4,2,1,1],.leaf [48,25,13,7,4,2,1,1],.leaf [48,25,13,7,4,2,1,1],.leaf [48,25,13,7,4,2,1,1],.leaf [48,25,13,7,4,2,1,1],.leaf [48,25,13,7,4,2,1,1]],.node 6 [.leaf [47,25,13,7,4,2,1,1],.leaf [47,25,13,7,4,2,1,1],.leaf [47,25,13,7,4,2,1,1],.leaf [47,25,13,7,4,2,1,1],.leaf [47,25,13,7,4,2,1,1],.leaf [47,25,13,7,4,2,1,1],.leaf [47,25,13,7,4,2,1,1]],.node 6 [.leaf [46,25,13,7,4,2,1,1],.leaf [46,25,13,7,4,2,1,1],.leaf [46,25,13,7,4,2,1,1],.leaf [46,25,13,7,4,2,1,1],.leaf [46,25,13,7,4,2,1,1],.leaf [46,25,13,7,4,2,1,1],.leaf [46,25,13,7,4,2,1,1]]],.node 4 [.node 7 [.leaf [48,24,13,7,4,2,1,1],.leaf [48,24,13,7,4,2,1,1],.leaf [48,24,13,7,4,2,1,1],.leaf [48,24,13,7,4,2,1,1],.leaf [48,24,13,7,4,2,1,1],.leaf [48,24,13,7,4,2,1,1],.leaf [48,24,13,7,4,2,1,1],.leaf [48,24,13,7,4,2,1,1]],.node 7 [.leaf [47,24,13,7,4,2,1,1],.leaf [47,24,13,7,4,2,1,1],.leaf [47,24,13,7,4,2,1,1],.leaf [47,24,13,7,4,2,1,1],.leaf [47,24,13,7,4,2,1,1],.leaf [47,24,13,7,4,2,1,1],.leaf [47,24,13,7,4,2,1,1],.leaf [47,24,13,7,4,2,1,1]],.node 7 [.leaf [46,24,13,7,4,2,1,1],.leaf [46,24,13,7,4,2,1,1],.leaf [46,24,13,7,4,2,1,1],.leaf [46,24,13,7,4,2,1,1],.leaf [46,24,13,7,4,2,1,1],.leaf [46,24,13,7,4,2,1,1],.leaf [46,24,13,7,4,2,1,1],.leaf [46,24,13,7,4,2,1,1]],.node 7 [.leaf [45,24,13,7,4,2,1,1],.leaf [45,24,13,7,4,2,1,1],.leaf [45,24,13,7,4,2,1,1],.leaf [45,24,13,7,4,2,1,1],.leaf [45,24,13,7,4,2,1,1],.leaf [45,24,13,7,4,2,1,1],.leaf [45,24,13,7,4,2,1,1],.leaf [45,24,13,7,4,2,1,1]],.node 7 [.leaf [44,24,13,7,4,2,1,1],.leaf [44,24,13,7,4,2,1,1],.leaf [44,24,13,7,4,2,1,1],.leaf [44,24,13,7,4,2,1,1],.leaf [44,24,13,7,4,2,1,1],.leaf [44,24,13,7,4,2,1,1],.leaf [44,24,13,7,4,2,1,1],.leaf [44,24,13,7,4,2,1,1]]]]]],.node 1 [.node 2 [.node 2 [.node 3 [.node 5 [.leaf [48,24,12,6,3,2,1,1],.leaf [48,24,12,6,3,2,1,1],.leaf [48,24,12,6,3,2,1,1],.leaf [48,24,12,6,3,2,1,1],.leaf [48,24,12,6,3,2,1,1],.leaf [48,24,12,6,3,2,1,1]],.node 5 [.leaf [47,24,12,6,3,2,1,1],.leaf [47,24,12,6,3,2,1,1],.leaf [47,24,12,6,3,2,1,1],.leaf [47,24,12,6,3,2,1,1],.leaf [47,24,12,6,3,2,1,1],.leaf [47,24,12,6,3,2,1,1]],.node 5 [.leaf [46,24,12,6,3,2,1,1],.leaf [46,24,12,6,3,2,1,1],.leaf [46,24,12,6,3,2,1,1],.leaf [46,24,12,6,3,2,1,1],.leaf [46,24,12,6,3,2,1,1],.leaf [46,24,12,6,3,2,1,1]],.node 5 [.leaf [45,24,12,6,3,2,1,1],.leaf [45,24,12,6,3,2,1,1],.leaf [45,24,12,6,3,2,1,1],.leaf [45,24,12,6,3,2,1,1],.leaf [45,24,12,6,3,2,1,1],.leaf [45,24,12,6,3,2,1,1]]],.node 3 [.node 6 [.leaf [46,23,12,6,3,2,1,1],.leaf [46,23,12,6,3,2,1,1],.leaf [46,23,12,6,3,2,1,1],.leaf [46,23,12,6,3,2,1,1],.leaf [46,23,12,6,3,2,1,1],.leaf [46,23,12,6,3,2,1,1],.leaf [46,23,12,6,3,2,1,1]],.node 6 [.leaf [45,23,12,6,3,2,1,1],.leaf [45,23,12,6,3,2,1,1],.leaf [45,23,12,6,3,2,1,1],.leaf [45,23,12,6,3,2,1,1],.leaf [45,23,12,6,3,2,1,1],.leaf [45,23,12,6,3,2,1,1],.leaf [45,23,12,6,3,2,1,1]],.node 6 [.leaf [44,23,12,6,3,2,1,1],.leaf [44,23,12,6,3,2,1,1],.leaf [44,23,12,6,3,2,1,1],.leaf [44,23,12,6,3,2,1,1],.leaf [44,23,12,6,3,2,1,1],.leaf [44,23,12,6,3,2,1,1],.leaf [44,23,12,6,3,2,1,1]],.node 6 [.leaf [43,23,12,6,3,2,1,1],.leaf [43,23,12,6,3,2,1,1],.leaf [43,23,12,6,3,2,1,1],.leaf [43,23,12,6,3,2,1,1],.leaf [43,23,12,6,3,2,1,1],.leaf [43,23,12,6,3,2,1,1],.leaf [43,23,12,6,3,2,1,1]]],.node 3 [.node 7 [.leaf [44,22,12,6,3,2,1,1],.leaf [44,22,12,6,3,2,1,1],.leaf [44,22,12,6,3,2,1,1],.leaf [44,22,12,6,3,2,1,1],.leaf [44,22,12,6,3,2,1,1],.leaf [44,22,12,6,3,2,1,1],.leaf [44,22,12,6,3,2,1,1],.leaf [44,22,12,6,3,2,1,1]],.node 7 [.leaf [43,22,12,6,3,2,1,1],.leaf [43,22,12,6,3,2,1,1],.leaf [43,22,12,6,3,2,1,1],.leaf [43,22,12,6,3,2,1,1],.leaf [43,22,12,6,3,2,1,1],.leaf [43,22,12,6,3,2,1,1],.leaf [43,22,12,6,3,2,1,1],.leaf [43,22,12,6,3,2,1,1]],.node 7 [.leaf [42,22,12,6,3,2,1,1],.leaf [42,22,12,6,3,2,1,1],.leaf [42,22,12,6,3,2,1,1],.leaf [42,22,12,6,3,2,1,1],.leaf [42,22,12,6,3,2,1,1],.leaf [42,22,12,6,3,2,1,1],.leaf [42,22,12,6,3,2,1,1],.leaf [42,22,12,6,3,2,1,1]],.node 7 [.leaf [41,22,12,6,3,2,1,1],.leaf [41,22,12,6,3,2,1,1],.leaf [41,22,12,6,3,2,1,1],.leaf [41,22,12,6,3,2,1,1],.leaf [41,22,12,6,3,2,1,1],.leaf [41,22,12,6,3,2,1,1],.leaf [41,22,12,6,3,2,1,1],.leaf [41,22,12,6,3,2,1,1]]]],.node 2 [.node 4 [.node 5 [.leaf [44,22,11,6,3,2,1,1],.leaf [44,22,11,6,3,2,1,1],.leaf [44,22,11,6,3,2,1,1],.leaf [44,22,11,6,3,2,1,1],.leaf [44,22,11,6,3,2,1,1],.leaf [44,22,11,6,3,2,1,1]],.node 5 [.leaf [43,22,11,6,3,2,1,1],.leaf [43,22,11,6,3,2,1,1],.leaf [43,22,11,6,3,2,1,1],.leaf [43,22,11,6,3,2,1,1],.leaf [43,22,11,6,3,2,1,1],.leaf [43,22,11,6,3,2,1,1]],.node 5 [.leaf [42,22,11,6,3,2,1,1],.leaf [42,22,11,6,3,2,1,1],.leaf [42,22,11,6,3,2,1,1],.leaf [42,22,11,6,3,2,1,1],.leaf [42,22,11,6,3,2,1,1],.leaf [42,22,11,6,3,2,1,1]],.node 5 [.leaf [41,22,11,6,3,2,1,1],.leaf [41,22,11,6,3,2,1,1],.leaf [41,22,11,6,3,2,1,1],.leaf [41,22,11,6,3,2,1,1],.leaf [41,22,11,6,3,2,1,1],.leaf [41,22,11,6,3,2,1,1]],.node 5 [.leaf [40,22,11,6,3,2,1,1],.leaf [40,22,11,6,3,2,1,1],.leaf [40,22,11,6,3,2,1,1],.leaf [40,22,11,6,3,2,1,1],.leaf [40,22,11,6,3,2,1,1],.leaf [40,22,11,6,3,2,1,1]]],.node 4 [.node 6 [.leaf [42,21,11,6,3,2,1,1],.leaf [42,21,11,6,3,2,1,1],.leaf [42,21,11,6,3,2,1,1],.leaf [42,21,11,6,3,2,1,1],.leaf [42,21,11,6,3,2,1,1],.leaf [42,21,11,6,3,2,1,1],.leaf [42,21,11,6,3,2,1,1]],.node 6 [.leaf [41,21,11,6,3,2,1,1],.leaf [41,21,11,6,3,2,1,1],.leaf [41,21,11,6,3,2,1,1],.leaf [41,21,11,6,3,2,1,1],.leaf [41,21,11,6,3,2,1,1],.leaf [41,21,11,6,3,2,1,1],.leaf [41,21,11,6,3,2,1,1]],.node 6 [.leaf [40,21,11,6,3,2,1,1],.leaf [40,21,11,6,3,2,1,1],.leaf [40,21,11,6,3,2,1,1],.leaf [40,21,11,6,3,2,1,1],.leaf [40,21,11,6,3,2,1,1],.leaf [40,21,11,6,3,2,1,1],.leaf [40,21,11,6,3,2,1,1]],.node 6 [.leaf [39,21,11,6,3,2,1,1],.leaf [39,21,11,6,3,2,1,1],.leaf [39,21,11,6,3,2,1,1],.leaf [39,21,11,6,3,2,1,1],.leaf [39,21,11,6,3,2,1,1],.leaf [39,21,11,6,3,2,1,1],.leaf [39,21,11,6,3,2,1,1]],.node 6 [.leaf [38,21,11,6,3,2,1,1],.leaf [38,21,11,6,3,2,1,1],.leaf [38,21,11,6,3,2,1,1],.leaf [38,21,11,6,3,2,1,1],.leaf [38,21,11,6,3,2,1,1],.leaf [38,21,11,6,3,2,1,1],.leaf [38,21,11,6,3,2,1,1]]],.node 4 [.node 7 [.leaf [40,20,11,6,3,2,1,1],.leaf [40,20,11,6,3,2,1,1],.leaf [40,20,11,6,3,2,1,1],.leaf [40,20,11,6,3,2,1,1],.leaf [40,20,11,6,3,2,1,1],.leaf [40,20,11,6,3,2,1,1],.leaf [40,20,11,6,3,2,1,1],.leaf [40,20,11,6,3,2,1,1]],.node 7 [.leaf [39,20,11,6,3,2,1,1],.leaf [39,20,11,6,3,2,1,1],.leaf [39,20,11,6,3,2,1,1],.leaf [39,20,11,6,3,2,1,1],.leaf [39,20,11,6,3,2,1,1],.leaf [39,20,11,6,3,2,1,1],.leaf [39,20,11,6,3,2,1,1],.leaf [39,20,11,6,3,2,1,1]],.node 7 [.leaf [38,20,11,6,3,2,1,1],.leaf [38,20,11,6,3,2,1,1],.leaf [38,20,11,6,3,2,1,1],.leaf [38,20,11,6,3,2,1,1],.leaf [38,20,11,6,3,2,1,1],.leaf [38,20,11,6,3,2,1,1],.leaf [38,20,11,6,3,2,1,1],.leaf [38,20,11,6,3,2,1,1]],.node 7 [.leaf [37,20,11,6,3,2,1,1],.leaf [37,20,11,6,3,2,1,1],.leaf [37,20,11,6,3,2,1,1],.leaf [37,20,11,6,3,2,1,1],.leaf [37,20,11,6,3,2,1,1],.leaf [37,20,11,6,3,2,1,1],.leaf [37,20,11,6,3,2,1,1],.leaf [37,20,11,6,3,2,1,1]],.node 7 [.leaf [36,20,11,6,3,2,1,1],.leaf [36,20,11,6,3,2,1,1],.leaf [36,20,11,6,3,2,1,1],.leaf [36,20,11,6,3,2,1,1],.leaf [36,20,11,6,3,2,1,1],.leaf [36,20,11,6,3,2,1,1],.leaf [36,20,11,6,3,2,1,1],.leaf [36,20,11,6,3,2,1,1]]]],.node 2 [.node 5 [.node 5 [.leaf [40,20,10,6,3,2,1,1],.leaf [40,20,10,6,3,2,1,1],.leaf [40,20,10,6,3,2,1,1],.leaf [40,20,10,6,3,2,1,1],.leaf [40,20,10,6,3,2,1,1],.leaf [40,20,10,6,3,2,1,1]],.node 5 [.leaf [39,20,10,6,3,2,1,1],.leaf [39,20,10,6,3,2,1,1],.leaf [39,20,10,6,3,2,1,1],.leaf [39,20,10,6,3,2,1,1],.leaf [39,20,10,6,3,2,1,1],.leaf [39,20,10,6,3,2,1,1]],.node 5 [.leaf [38,20,10,6,3,2,1,1],.leaf [38,20,10,6,3,2,1,1],.leaf [38,20,10,6,3,2,1,1],.leaf [38,20,10,6,3,2,1,1],.leaf [38,20,10,6,3,2,1,1],.leaf [38,20,10,6,3,2,1,1]],.node 5 [.leaf [37,20,10,6,3,2,1,1],.leaf [37,20,10,6,3,2,1,1],.leaf [37,20,10,6,3,2,1,1],.leaf [37,20,10,6,3,2,1,1],.leaf [37,20,10,6,3,2,1,1],.leaf [37,20,10,6,3,2,1,1]],.node 5 [.leaf [36,20,10,6,3,2,1,1],.leaf [36,20,10,6,3,2,1,1],.leaf [36,20,10,6,3,2,1,1],.leaf [36,20,10,6,3,2,1,1],.leaf [36,20,10,6,3,2,1,1],.leaf [36,20,10,6,3,2,1,1]],.node 5 [.leaf [35,20,10,6,3,2,1,1],.leaf [35,20,10,6,3,2,1,1],.leaf [35,20,10,6,3,2,1,1],.leaf [35,20,10,6,3,2,1,1],.leaf [35,20,10,6,3,2,1,1],.leaf [35,20,10,6,3,2,1,1]]],.node 5 [.node 6 [.leaf [38,19,10,6,3,2,1,1],.leaf [38,19,10,6,3,2,1,1],.leaf [38,19,10,6,3,2,1,1],.leaf [38,19,10,6,3,2,1,1],.leaf [38,19,10,6,3,2,1,1],.leaf [38,19,10,6,3,2,1,1],.leaf [38,19,10,6,3,2,1,1]],.node 6 [.leaf [37,19,10,6,3,2,1,1],.leaf [37,19,10,6,3,2,1,1],.leaf [37,19,10,6,3,2,1,1],.leaf [37,19,10,6,3,2,1,1],.leaf [37,19,10,6,3,2,1,1],.leaf [37,19,10,6,3,2,1,1],.leaf [37,19,10,6,3,2,1,1]],.node 6 [.leaf [36,19,10,6,3,2,1,1],.leaf [36,19,10,6,3,2,1,1],.leaf [36,19,10,6,3,2,1,1],.leaf [36,19,10,6,3,2,1,1],.leaf [36,19,10,6,3,2,1,1],.leaf [36,19,10,6,3,2,1,1],.leaf [36,19,10,6,3,2,1,1]],.node 6 [.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1]],.node 6 [.leaf [34,19,10,6,3,2,1,1],.leaf [34,19,10,6,3,2,1,1],.leaf [34,19,10,6,3,2,1,1],.leaf [34,19,10,6,3,2,1,1],.leaf [34,19,10,6,3,2,1,1],.leaf [34,19,10,6,3,2,1,1],.leaf [34,19,10,6,3,2,1,1]],.node 6 [.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1],.leaf [35,19,10,6,3,2,1,1]]],.node 5 [.node 7 [.leaf [36,18,10,6,3,2,1,1],.leaf [36,18,10,6,3,2,1,1],.leaf [36,18,10,6,3,2,1,1],.leaf [36,18,10,6,3,2,1,1],.leaf [36,18,10,6,3,2,1,1],.leaf [36,18,10,6,3,2,1,1],.leaf [36,18,10,6,3,2,1,1],.leaf [36,18,10,6,3,2,1,1]],.node 7 [.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1]],.node 7 [.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1]],.node 7 [.leaf [33,18,10,6,3,2,1,1],.leaf [33,18,10,6,3,2,1,1],.leaf [33,18,10,6,3,2,1,1],.leaf [33,18,10,6,3,2,1,1],.leaf [33,18,10,6,3,2,1,1],.leaf [33,18,10,6,3,2,1,1],.leaf [33,18,10,6,3,2,1,1],.leaf [33,18,10,6,3,2,1,1]],.node 7 [.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1],.leaf [34,18,10,6,3,2,1,1]],.node 7 [.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1],.leaf [35,18,10,6,3,2,1,1]]]]],.node 2 [.node 3 [.node 3 [.node 5 [.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1]],.node 5 [.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1]],.node 5 [.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1]],.node 5 [.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1]]],.node 3 [.node 6 [.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1]],.node 6 [.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1]],.node 6 [.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1]],.node 6 [.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1]]],.node 3 [.node 7 [.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1]],.node 7 [.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1]],.node 7 [.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1]],.node 7 [.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1]]],.node 3 [.node 8 [.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1]],.node 8 [.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1]],.node 8 [.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1]],.node 8 [.leaf [32,18,10,5,3,2,1,1],.leaf [32,18,10,5,3,2,1,1],.leaf [32,18,10,5,3,2,1,1],.leaf [32,18,10,5,3,2,1,1],.leaf [32,18,10,5,3,2,1,1],.leaf [32,18,10,5,3,2,1,1],.leaf [32,18,10,5,3,2,1,1],.leaf [32,18,10,5,3,2,1,1],.leaf [32,18,10,5,3,2,1,1]]]],.node 3 [.node 4 [.node 5 [.leaf [36,18,9,5,3,2,1,1],.leaf [36,18,9,5,3,2,1,1],.leaf [36,18,9,5,3,2,1,1],.leaf [36,18,9,5,3,2,1,1],.leaf [36,18,9,5,3,2,1,1],.leaf [36,18,9,5,3,2,1,1]],.node 5 [.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1]],.node 5 [.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1]],.node 5 [.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1]],.node 5 [.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1]]],.node 4 [.node 6 [.leaf [34,17,9,5,3,2,1,1],.leaf [34,17,9,5,3,2,1,1],.leaf [34,17,9,5,3,2,1,1],.leaf [34,17,9,5,3,2,1,1],.leaf [34,17,9,5,3,2,1,1],.leaf [34,17,9,5,3,2,1,1],.leaf [34,17,9,5,3,2,1,1]],.node 6 [.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1]],.node 6 [.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1]],.node 6 [.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1]],.node 6 [.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1]]],.node 4 [.node 7 [.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1]],.node 7 [.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1]],.node 7 [.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1],.leaf [31,17,9,5,3,2,1,1]],.node 7 [.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1],.leaf [32,17,9,5,3,2,1,1]],.node 7 [.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1],.leaf [33,17,9,5,3,2,1,1]]],.node 4 [.node 8 [.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1]],.node 8 [.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1],.leaf [32,18,9,5,3,2,1,1]],.node 8 [.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1],.leaf [33,18,9,5,3,2,1,1]],.node 8 [.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1],.leaf [34,18,9,5,3,2,1,1]],.node 8 [.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1],.leaf [35,18,9,5,3,2,1,1]]]],.node 3 [.node 5 [.node 5 [.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1]],.node 5 [.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1]],.node 5 [.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1]],.node 5 [.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1]],.node 5 [.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1]],.node 5 [.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1]]],.node 5 [.node 6 [.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1]],.node 6 [.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1]],.node 6 [.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1],.leaf [33,18,10,5,3,2,1,1]],.node 6 [.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1],.leaf [34,18,10,5,3,2,1,1]],.node 6 [.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1],.leaf [35,18,10,5,3,2,1,1]],.node 6 [.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1],.leaf [36,18,10,5,3,2,1,1]]],.node 5 [.node 7 [.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1]],.node 7 [.leaf [34,19,10,5,3,2,1,1],.leaf [34,19,10,5,3,2,1,1],.leaf [34,19,10,5,3,2,1,1],.leaf [34,19,10,5,3,2,1,1],.leaf [34,19,10,5,3,2,1,1],.leaf [34,19,10,5,3,2,1,1],.leaf [34,19,10,5,3,2,1,1],.leaf [34,19,10,5,3,2,1,1]],.node 7 [.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1],.leaf [35,19,10,5,3,2,1,1]],.node 7 [.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1],.leaf [36,19,10,5,3,2,1,1]],.node 7 [.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1],.leaf [37,19,10,5,3,2,1,1]],.node 7 [.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1],.leaf [38,19,10,5,3,2,1,1]]],.node 5 [.node 8 [.leaf [35,20,10,5,3,2,1,1],.leaf [35,20,10,5,3,2,1,1],.leaf [35,20,10,5,3,2,1,1],.leaf [35,20,10,5,3,2,1,1],.leaf [35,20,10,5,3,2,1,1],.leaf [35,20,10,5,3,2,1,1],.leaf [35,20,10,5,3,2,1,1],.leaf [35,20,10,5,3,2,1,1],.leaf [35,20,10,5,3,2,1,1]],.node 8 [.leaf [36,20,10,5,3,2,1,1],.leaf [36,20,10,5,3,2,1,1],.leaf [36,20,10,5,3,2,1,1],.leaf [36,20,10,5,3,2,1,1],.leaf [36,20,10,5,3,2,1,1],.leaf [36,20,10,5,3,2,1,1],.leaf [36,20,10,5,3,2,1,1],.leaf [36,20,10,5,3,2,1,1],.leaf [36,20,10,5,3,2,1,1]],.node 8 [.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1],.leaf [37,20,10,5,3,2,1,1]],.node 8 [.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1],.leaf [38,20,10,5,3,2,1,1]],.node 8 [.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1],.leaf [39,20,10,5,3,2,1,1]],.node 8 [.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1],.leaf [40,20,10,5,3,2,1,1]]]]]]]

public theorem upperBound_16 : UpperBound 16 927 :=
  upperBound_of_certTree 16 927 certTree_16 (by omega) (by decide)

private def certTree_17 : CertTree :=
  .node 1 [.node 1 [.node 1 [.node 1 [.node 1 [.node 1 [.leaf [128,64,32,16,8,4,2,1,1],.leaf [127,64,32,16,8,4,2,1,1]],.node 1 [.leaf [126,63,32,16,8,4,2,1,1],.leaf [125,63,32,16,8,4,2,1,1]]],.node 1 [.node 2 [.leaf [124,62,31,16,8,4,2,1,1],.leaf [123,62,31,16,8,4,2,1,1],.leaf [122,62,31,16,8,4,2,1,1]],.node 2 [.leaf [122,61,31,16,8,4,2,1,1],.leaf [121,61,31,16,8,4,2,1,1],.leaf [120,61,31,16,8,4,2,1,1]]]],.node 1 [.node 2 [.node 3 [.leaf [120,60,30,15,8,4,2,1,1],.leaf [119,60,30,15,8,4,2,1,1],.leaf [118,60,30,15,8,4,2,1,1],.leaf [117,60,30,15,8,4,2,1,1]],.node 3 [.leaf [118,59,30,15,8,4,2,1,1],.leaf [117,59,30,15,8,4,2,1,1],.leaf [116,59,30,15,8,4,2,1,1],.leaf [115,59,30,15,8,4,2,1,1]],.node 3 [.leaf [116,58,30,15,8,4,2,1,1],.leaf [115,58,30,15,8,4,2,1,1],.leaf [114,58,30,15,8,4,2,1,1],.leaf [113,58,30,15,8,4,2,1,1]]],.node 2 [.node 4 [.leaf [116,58,29,15,8,4,2,1,1],.leaf [115,58,29,15,8,4,2,1,1],.leaf [114,58,29,15,8,4,2,1,1],.leaf [113,58,29,15,8,4,2,1,1],.leaf [112,58,29,15,8,4,2,1,1]],.node 4 [.leaf [114,57,29,15,8,4,2,1,1],.leaf [113,57,29,15,8,4,2,1,1],.leaf [112,57,29,15,8,4,2,1,1],.leaf [111,57,29,15,8,4,2,1,1],.leaf [110,57,29,15,8,4,2,1,1]],.node 4 [.leaf [112,56,29,15,8,4,2,1,1],.leaf [111,56,29,15,8,4,2,1,1],.leaf [110,56,29,15,8,4,2,1,1],.leaf [109,56,29,15,8,4,2,1,1],.leaf [108,56,29,15,8,4,2,1,1]]]]],.node 1 [.node 2 [.node 3 [.node 3 [.leaf [112,56,28,14,7,4,2,1,1],.leaf [111,56,28,14,7,4,2,1,1],.leaf [110,56,28,14,7,4,2,1,1],.leaf [109,56,28,14,7,4,2,1,1]],.node 3 [.leaf [110,55,28,14,7,4,2,1,1],.leaf [109,55,28,14,7,4,2,1,1],.leaf [108,55,28,14,7,4,2,1,1],.leaf [107,55,28,14,7,4,2,1,1]],.node 3 [.leaf [108,54,28,14,7,4,2,1,1],.leaf [107,54,28,14,7,4,2,1,1],.leaf [106,54,28,14,7,4,2,1,1],.leaf [105,54,28,14,7,4,2,1,1]],.node 3 [.leaf [106,53,28,14,7,4,2,1,1],.leaf [105,53,28,14,7,4,2,1,1],.leaf [104,53,28,14,7,4,2,1,1],.leaf [103,53,28,14,7,4,2,1,1]]],.node 3 [.node 4 [.leaf [108,54,27,14,7,4,2,1,1],.leaf [107,54,27,14,7,4,2,1,1],.leaf [106,54,27,14,7,4,2,1,1],.leaf [105,54,27,14,7,4,2,1,1],.leaf [104,54,27,14,7,4,2,1,1]],.node 4 [.leaf [106,53,27,14,7,4,2,1,1],.leaf [105,53,27,14,7,4,2,1,1],.leaf [104,53,27,14,7,4,2,1,1],.leaf [103,53,27,14,7,4,2,1,1],.leaf [102,53,27,14,7,4,2,1,1]],.node 4 [.leaf [104,52,27,14,7,4,2,1,1],.leaf [103,52,27,14,7,4,2,1,1],.leaf [102,52,27,14,7,4,2,1,1],.leaf [101,52,27,14,7,4,2,1,1],.leaf [100,52,27,14,7,4,2,1,1]],.node 4 [.leaf [102,51,27,14,7,4,2,1,1],.leaf [101,51,27,14,7,4,2,1,1],.leaf [100,51,27,14,7,4,2,1,1],.leaf [99,51,27,14,7,4,2,1,1],.leaf [98,51,27,14,7,4,2,1,1]]],.node 3 [.node 5 [.leaf [104,52,26,14,7,4,2,1,1],.leaf [103,52,26,14,7,4,2,1,1],.leaf [102,52,26,14,7,4,2,1,1],.leaf [101,52,26,14,7,4,2,1,1],.leaf [100,52,26,14,7,4,2,1,1],.leaf [99,52,26,14,7,4,2,1,1]],.node 5 [.leaf [102,51,26,14,7,4,2,1,1],.leaf [101,51,26,14,7,4,2,1,1],.leaf [100,51,26,14,7,4,2,1,1],.leaf [99,51,26,14,7,4,2,1,1],.leaf [98,51,26,14,7,4,2,1,1],.leaf [97,51,26,14,7,4,2,1,1]],.node 5 [.leaf [100,50,26,14,7,4,2,1,1],.leaf [99,50,26,14,7,4,2,1,1],.leaf [98,50,26,14,7,4,2,1,1],.leaf [97,50,26,14,7,4,2,1,1],.leaf [96,50,26,14,7,4,2,1,1],.leaf [95,50,26,14,7,4,2,1,1]],.node 5 [.leaf [98,49,26,14,7,4,2,1,1],.leaf [97,49,26,14,7,4,2,1,1],.leaf [96,49,26,14,7,4,2,1,1],.leaf [95,49,26,14,7,4,2,1,1],.leaf [94,49,26,14,7,4,2,1,1],.leaf [93,49,26,14,7,4,2,1,1]]]],.node 2 [.node 4 [.node 5 [.leaf [104,52,26,13,7,4,2,1,1],.leaf [103,52,26,13,7,4,2,1,1],.leaf [102,52,26,13,7,4,2,1,1],.leaf [101,52,26,13,7,4,2,1,1],.leaf [100,52,26,13,7,4,2,1,1],.leaf [99,52,26,13,7,4,2,1,1]],.node 5 [.leaf [102,51,26,13,7,4,2,1,1],.leaf [101,51,26,13,7,4,2,1,1],.leaf [100,51,26,13,7,4,2,1,1],.leaf [99,51,26,13,7,4,2,1,1],.leaf [98,51,26,13,7,4,2,1,1],.leaf [97,51,26,13,7,4,2,1,1]],.node 5 [.leaf [100,50,26,13,7,4,2,1,1],.leaf [99,50,26,13,7,4,2,1,1],.leaf [98,50,26,13,7,4,2,1,1],.leaf [97,50,26,13,7,4,2,1,1],.leaf [96,50,26,13,7,4,2,1,1],.leaf [95,50,26,13,7,4,2,1,1]],.node 5 [.leaf [98,49,26,13,7,4,2,1,1],.leaf [97,49,26,13,7,4,2,1,1],.leaf [96,49,26,13,7,4,2,1,1],.leaf [95,49,26,13,7,4,2,1,1],.leaf [94,49,26,13,7,4,2,1,1],.leaf [93,49,26,13,7,4,2,1,1]],.node 5 [.leaf [96,48,26,13,7,4,2,1,1],.leaf [95,48,26,13,7,4,2,1,1],.leaf [94,48,26,13,7,4,2,1,1],.leaf [93,48,26,13,7,4,2,1,1],.leaf [92,48,26,13,7,4,2,1,1],.leaf [91,48,26,13,7,4,2,1,1]]],.node 4 [.node 6 [.leaf [100,50,25,13,7,4,2,1,1],.leaf [99,50,25,13,7,4,2,1,1],.leaf [98,50,25,13,7,4,2,1,1],.leaf [97,50,25,13,7,4,2,1,1],.leaf [96,50,25,13,7,4,2,1,1],.leaf [95,50,25,13,7,4,2,1,1],.leaf [94,50,25,13,7,4,2,1,1]],.node 6 [.leaf [98,49,25,13,7,4,2,1,1],.leaf [97,49,25,13,7,4,2,1,1],.leaf [96,49,25,13,7,4,2,1,1],.leaf [95,49,25,13,7,4,2,1,1],.leaf [94,49,25,13,7,4,2,1,1],.leaf [93,49,25,13,7,4,2,1,1],.leaf [92,49,25,13,7,4,2,1,1]],.node 6 [.leaf [96,48,25,13,7,4,2,1,1],.leaf [95,48,25,13,7,4,2,1,1],.leaf [94,48,25,13,7,4,2,1,1],.leaf [93,48,25,13,7,4,2,1,1],.leaf [92,48,25,13,7,4,2,1,1],.leaf [91,48,25,13,7,4,2,1,1],.leaf [90,48,25,13,7,4,2,1,1]],.node 6 [.leaf [94,47,25,13,7,4,2,1,1],.leaf [93,47,25,13,7,4,2,1,1],.leaf [92,47,25,13,7,4,2,1,1],.leaf [91,47,25,13,7,4,2,1,1],.leaf [90,47,25,13,7,4,2,1,1],.leaf [89,47,25,13,7,4,2,1,1],.leaf [88,47,25,13,7,4,2,1,1]],.node 6 [.leaf [92,46,25,13,7,4,2,1,1],.leaf [91,46,25,13,7,4,2,1,1],.leaf [90,46,25,13,7,4,2,1,1],.leaf [89,46,25,13,7,4,2,1,1],.leaf [88,46,25,13,7,4,2,1,1],.leaf [87,46,25,13,7,4,2,1,1],.leaf [86,46,25,13,7,4,2,1,1]]],.node 4 [.node 7 [.leaf [96,48,24,13,7,4,2,1,1],.leaf [95,48,24,13,7,4,2,1,1],.leaf [94,48,24,13,7,4,2,1,1],.leaf [93,48,24,13,7,4,2,1,1],.leaf [92,48,24,13,7,4,2,1,1],.leaf [91,48,24,13,7,4,2,1,1],.leaf [90,48,24,13,7,4,2,1,1],.leaf [89,48,24,13,7,4,2,1,1]],.node 7 [.leaf [94,47,24,13,7,4,2,1,1],.leaf [93,47,24,13,7,4,2,1,1],.leaf [92,47,24,13,7,4,2,1,1],.leaf [91,47,24,13,7,4,2,1,1],.leaf [90,47,24,13,7,4,2,1,1],.leaf [89,47,24,13,7,4,2,1,1],.leaf [88,47,24,13,7,4,2,1,1],.leaf [87,47,24,13,7,4,2,1,1]],.node 7 [.leaf [92,46,24,13,7,4,2,1,1],.leaf [91,46,24,13,7,4,2,1,1],.leaf [90,46,24,13,7,4,2,1,1],.leaf [89,46,24,13,7,4,2,1,1],.leaf [88,46,24,13,7,4,2,1,1],.leaf [87,46,24,13,7,4,2,1,1],.leaf [86,46,24,13,7,4,2,1,1],.leaf [85,46,24,13,7,4,2,1,1]],.node 7 [.leaf [90,45,24,13,7,4,2,1,1],.leaf [89,45,24,13,7,4,2,1,1],.leaf [88,45,24,13,7,4,2,1,1],.leaf [87,45,24,13,7,4,2,1,1],.leaf [86,45,24,13,7,4,2,1,1],.leaf [85,45,24,13,7,4,2,1,1],.leaf [84,45,24,13,7,4,2,1,1],.leaf [83,45,24,13,7,4,2,1,1]],.node 7 [.leaf [88,44,24,13,7,4,2,1,1],.leaf [87,44,24,13,7,4,2,1,1],.leaf [86,44,24,13,7,4,2,1,1],.leaf [85,44,24,13,7,4,2,1,1],.leaf [84,44,24,13,7,4,2,1,1],.leaf [83,44,24,13,7,4,2,1,1],.leaf [82,44,24,13,7,4,2,1,1],.leaf [81,44,24,13,7,4,2,1,1]]]]]],.node 1 [.node 2 [.node 2 [.node 3 [.node 5 [.leaf [96,48,24,12,6,3,2,1,1],.leaf [95,48,24,12,6,3,2,1,1],.leaf [94,48,24,12,6,3,2,1,1],.leaf [93,48,24,12,6,3,2,1,1],.leaf [92,48,24,12,6,3,2,1,1],.leaf [91,48,24,12,6,3,2,1,1]],.node 5 [.leaf [94,47,24,12,6,3,2,1,1],.leaf [93,47,24,12,6,3,2,1,1],.leaf [92,47,24,12,6,3,2,1,1],.leaf [91,47,24,12,6,3,2,1,1],.leaf [90,47,24,12,6,3,2,1,1],.leaf [89,47,24,12,6,3,2,1,1]],.node 5 [.leaf [92,46,24,12,6,3,2,1,1],.leaf [91,46,24,12,6,3,2,1,1],.leaf [90,46,24,12,6,3,2,1,1],.leaf [89,46,24,12,6,3,2,1,1],.leaf [88,46,24,12,6,3,2,1,1],.leaf [87,46,24,12,6,3,2,1,1]],.node 5 [.leaf [90,45,24,12,6,3,2,1,1],.leaf [89,45,24,12,6,3,2,1,1],.leaf [88,45,24,12,6,3,2,1,1],.leaf [87,45,24,12,6,3,2,1,1],.leaf [86,45,24,12,6,3,2,1,1],.leaf [85,45,24,12,6,3,2,1,1]]],.node 3 [.node 6 [.leaf [92,46,23,12,6,3,2,1,1],.leaf [91,46,23,12,6,3,2,1,1],.leaf [90,46,23,12,6,3,2,1,1],.leaf [89,46,23,12,6,3,2,1,1],.leaf [88,46,23,12,6,3,2,1,1],.leaf [87,46,23,12,6,3,2,1,1],.leaf [86,46,23,12,6,3,2,1,1]],.node 6 [.leaf [90,45,23,12,6,3,2,1,1],.leaf [89,45,23,12,6,3,2,1,1],.leaf [88,45,23,12,6,3,2,1,1],.leaf [87,45,23,12,6,3,2,1,1],.leaf [86,45,23,12,6,3,2,1,1],.leaf [85,45,23,12,6,3,2,1,1],.leaf [84,45,23,12,6,3,2,1,1]],.node 6 [.leaf [88,44,23,12,6,3,2,1,1],.leaf [87,44,23,12,6,3,2,1,1],.leaf [86,44,23,12,6,3,2,1,1],.leaf [85,44,23,12,6,3,2,1,1],.leaf [84,44,23,12,6,3,2,1,1],.leaf [83,44,23,12,6,3,2,1,1],.leaf [82,44,23,12,6,3,2,1,1]],.node 6 [.leaf [86,43,23,12,6,3,2,1,1],.leaf [85,43,23,12,6,3,2,1,1],.leaf [84,43,23,12,6,3,2,1,1],.leaf [83,43,23,12,6,3,2,1,1],.leaf [82,43,23,12,6,3,2,1,1],.leaf [81,43,23,12,6,3,2,1,1],.leaf [80,43,23,12,6,3,2,1,1]]],.node 3 [.node 7 [.leaf [88,44,22,12,6,3,2,1,1],.leaf [87,44,22,12,6,3,2,1,1],.leaf [86,44,22,12,6,3,2,1,1],.leaf [85,44,22,12,6,3,2,1,1],.leaf [84,44,22,12,6,3,2,1,1],.leaf [83,44,22,12,6,3,2,1,1],.leaf [82,44,22,12,6,3,2,1,1],.leaf [81,44,22,12,6,3,2,1,1]],.node 7 [.leaf [86,43,22,12,6,3,2,1,1],.leaf [85,43,22,12,6,3,2,1,1],.leaf [84,43,22,12,6,3,2,1,1],.leaf [83,43,22,12,6,3,2,1,1],.leaf [82,43,22,12,6,3,2,1,1],.leaf [81,43,22,12,6,3,2,1,1],.leaf [80,43,22,12,6,3,2,1,1],.leaf [79,43,22,12,6,3,2,1,1]],.node 7 [.leaf [84,42,22,12,6,3,2,1,1],.leaf [83,42,22,12,6,3,2,1,1],.leaf [82,42,22,12,6,3,2,1,1],.leaf [81,42,22,12,6,3,2,1,1],.leaf [80,42,22,12,6,3,2,1,1],.leaf [79,42,22,12,6,3,2,1,1],.leaf [78,42,22,12,6,3,2,1,1],.leaf [77,42,22,12,6,3,2,1,1]],.node 7 [.leaf [82,41,22,12,6,3,2,1,1],.leaf [81,41,22,12,6,3,2,1,1],.leaf [80,41,22,12,6,3,2,1,1],.leaf [79,41,22,12,6,3,2,1,1],.leaf [78,41,22,12,6,3,2,1,1],.leaf [77,41,22,12,6,3,2,1,1],.leaf [76,41,22,12,6,3,2,1,1],.leaf [75,41,22,12,6,3,2,1,1]]]],.node 2 [.node 4 [.node 5 [.leaf [88,44,22,11,6,3,2,1,1],.leaf [87,44,22,11,6,3,2,1,1],.leaf [86,44,22,11,6,3,2,1,1],.leaf [85,44,22,11,6,3,2,1,1],.leaf [84,44,22,11,6,3,2,1,1],.leaf [83,44,22,11,6,3,2,1,1]],.node 5 [.leaf [86,43,22,11,6,3,2,1,1],.leaf [85,43,22,11,6,3,2,1,1],.leaf [84,43,22,11,6,3,2,1,1],.leaf [83,43,22,11,6,3,2,1,1],.leaf [82,43,22,11,6,3,2,1,1],.leaf [81,43,22,11,6,3,2,1,1]],.node 5 [.leaf [84,42,22,11,6,3,2,1,1],.leaf [83,42,22,11,6,3,2,1,1],.leaf [82,42,22,11,6,3,2,1,1],.leaf [81,42,22,11,6,3,2,1,1],.leaf [80,42,22,11,6,3,2,1,1],.leaf [79,42,22,11,6,3,2,1,1]],.node 5 [.leaf [82,41,22,11,6,3,2,1,1],.leaf [81,41,22,11,6,3,2,1,1],.leaf [80,41,22,11,6,3,2,1,1],.leaf [79,41,22,11,6,3,2,1,1],.leaf [78,41,22,11,6,3,2,1,1],.leaf [77,41,22,11,6,3,2,1,1]],.node 5 [.leaf [80,40,22,11,6,3,2,1,1],.leaf [79,40,22,11,6,3,2,1,1],.leaf [78,40,22,11,6,3,2,1,1],.leaf [77,40,22,11,6,3,2,1,1],.leaf [76,40,22,11,6,3,2,1,1],.leaf [75,40,22,11,6,3,2,1,1]]],.node 4 [.node 6 [.leaf [84,42,21,11,6,3,2,1,1],.leaf [83,42,21,11,6,3,2,1,1],.leaf [82,42,21,11,6,3,2,1,1],.leaf [81,42,21,11,6,3,2,1,1],.leaf [80,42,21,11,6,3,2,1,1],.leaf [79,42,21,11,6,3,2,1,1],.leaf [78,42,21,11,6,3,2,1,1]],.node 6 [.leaf [82,41,21,11,6,3,2,1,1],.leaf [81,41,21,11,6,3,2,1,1],.leaf [80,41,21,11,6,3,2,1,1],.leaf [79,41,21,11,6,3,2,1,1],.leaf [78,41,21,11,6,3,2,1,1],.leaf [77,41,21,11,6,3,2,1,1],.leaf [76,41,21,11,6,3,2,1,1]],.node 6 [.leaf [80,40,21,11,6,3,2,1,1],.leaf [79,40,21,11,6,3,2,1,1],.leaf [78,40,21,11,6,3,2,1,1],.leaf [77,40,21,11,6,3,2,1,1],.leaf [76,40,21,11,6,3,2,1,1],.leaf [75,40,21,11,6,3,2,1,1],.leaf [74,40,21,11,6,3,2,1,1]],.node 6 [.leaf [78,39,21,11,6,3,2,1,1],.leaf [77,39,21,11,6,3,2,1,1],.leaf [76,39,21,11,6,3,2,1,1],.leaf [75,39,21,11,6,3,2,1,1],.leaf [74,39,21,11,6,3,2,1,1],.leaf [73,39,21,11,6,3,2,1,1],.leaf [72,39,21,11,6,3,2,1,1]],.node 6 [.leaf [76,38,21,11,6,3,2,1,1],.leaf [75,38,21,11,6,3,2,1,1],.leaf [74,38,21,11,6,3,2,1,1],.leaf [73,38,21,11,6,3,2,1,1],.leaf [72,38,21,11,6,3,2,1,1],.leaf [71,38,21,11,6,3,2,1,1],.leaf [70,38,21,11,6,3,2,1,1]]],.node 4 [.node 7 [.leaf [80,40,20,11,6,3,2,1,1],.leaf [79,40,20,11,6,3,2,1,1],.leaf [78,40,20,11,6,3,2,1,1],.leaf [77,40,20,11,6,3,2,1,1],.leaf [76,40,20,11,6,3,2,1,1],.leaf [75,40,20,11,6,3,2,1,1],.leaf [74,40,20,11,6,3,2,1,1],.leaf [73,40,20,11,6,3,2,1,1]],.node 7 [.leaf [78,39,20,11,6,3,2,1,1],.leaf [77,39,20,11,6,3,2,1,1],.leaf [76,39,20,11,6,3,2,1,1],.leaf [75,39,20,11,6,3,2,1,1],.leaf [74,39,20,11,6,3,2,1,1],.leaf [73,39,20,11,6,3,2,1,1],.leaf [72,39,20,11,6,3,2,1,1],.leaf [71,39,20,11,6,3,2,1,1]],.node 7 [.leaf [76,38,20,11,6,3,2,1,1],.leaf [75,38,20,11,6,3,2,1,1],.leaf [74,38,20,11,6,3,2,1,1],.leaf [73,38,20,11,6,3,2,1,1],.leaf [72,38,20,11,6,3,2,1,1],.leaf [71,38,20,11,6,3,2,1,1],.leaf [70,38,20,11,6,3,2,1,1],.leaf [69,38,20,11,6,3,2,1,1]],.node 7 [.leaf [74,37,20,11,6,3,2,1,1],.leaf [73,37,20,11,6,3,2,1,1],.leaf [72,37,20,11,6,3,2,1,1],.leaf [71,37,20,11,6,3,2,1,1],.leaf [70,37,20,11,6,3,2,1,1],.leaf [69,37,20,11,6,3,2,1,1],.leaf [68,37,20,11,6,3,2,1,1],.leaf [67,37,20,11,6,3,2,1,1]],.node 7 [.leaf [72,36,20,11,6,3,2,1,1],.leaf [71,36,20,11,6,3,2,1,1],.leaf [70,36,20,11,6,3,2,1,1],.leaf [69,36,20,11,6,3,2,1,1],.leaf [68,36,20,11,6,3,2,1,1],.leaf [67,36,20,11,6,3,2,1,1],.leaf [66,36,20,11,6,3,2,1,1],.leaf [65,36,20,11,6,3,2,1,1]]]],.node 2 [.node 5 [.node 5 [.leaf [80,40,20,10,6,3,2,1,1],.leaf [79,40,20,10,6,3,2,1,1],.leaf [78,40,20,10,6,3,2,1,1],.leaf [77,40,20,10,6,3,2,1,1],.leaf [76,40,20,10,6,3,2,1,1],.leaf [75,40,20,10,6,3,2,1,1]],.node 5 [.leaf [78,39,20,10,6,3,2,1,1],.leaf [77,39,20,10,6,3,2,1,1],.leaf [76,39,20,10,6,3,2,1,1],.leaf [75,39,20,10,6,3,2,1,1],.leaf [74,39,20,10,6,3,2,1,1],.leaf [73,39,20,10,6,3,2,1,1]],.node 5 [.leaf [76,38,20,10,6,3,2,1,1],.leaf [75,38,20,10,6,3,2,1,1],.leaf [74,38,20,10,6,3,2,1,1],.leaf [73,38,20,10,6,3,2,1,1],.leaf [72,38,20,10,6,3,2,1,1],.leaf [71,38,20,10,6,3,2,1,1]],.node 5 [.leaf [74,37,20,10,6,3,2,1,1],.leaf [73,37,20,10,6,3,2,1,1],.leaf [72,37,20,10,6,3,2,1,1],.leaf [71,37,20,10,6,3,2,1,1],.leaf [70,37,20,10,6,3,2,1,1],.leaf [69,37,20,10,6,3,2,1,1]],.node 5 [.leaf [72,36,20,10,6,3,2,1,1],.leaf [71,36,20,10,6,3,2,1,1],.leaf [70,36,20,10,6,3,2,1,1],.leaf [69,36,20,10,6,3,2,1,1],.leaf [68,36,20,10,6,3,2,1,1],.leaf [67,36,20,10,6,3,2,1,1]],.node 5 [.leaf [70,35,20,10,6,3,2,1,1],.leaf [69,35,20,10,6,3,2,1,1],.leaf [68,35,20,10,6,3,2,1,1],.leaf [67,35,20,10,6,3,2,1,1],.leaf [66,35,20,10,6,3,2,1,1],.leaf [65,35,20,10,6,3,2,1,1]]],.node 5 [.node 6 [.leaf [76,38,19,10,6,3,2,1,1],.leaf [75,38,19,10,6,3,2,1,1],.leaf [74,38,19,10,6,3,2,1,1],.leaf [73,38,19,10,6,3,2,1,1],.leaf [72,38,19,10,6,3,2,1,1],.leaf [71,38,19,10,6,3,2,1,1],.leaf [70,38,19,10,6,3,2,1,1]],.node 6 [.leaf [74,37,19,10,6,3,2,1,1],.leaf [73,37,19,10,6,3,2,1,1],.leaf [72,37,19,10,6,3,2,1,1],.leaf [71,37,19,10,6,3,2,1,1],.leaf [70,37,19,10,6,3,2,1,1],.leaf [69,37,19,10,6,3,2,1,1],.leaf [68,37,19,10,6,3,2,1,1]],.node 6 [.leaf [72,36,19,10,6,3,2,1,1],.leaf [71,36,19,10,6,3,2,1,1],.leaf [70,36,19,10,6,3,2,1,1],.leaf [69,36,19,10,6,3,2,1,1],.leaf [68,36,19,10,6,3,2,1,1],.leaf [67,36,19,10,6,3,2,1,1],.leaf [66,36,19,10,6,3,2,1,1]],.node 6 [.leaf [70,35,19,10,6,3,2,1,1],.leaf [69,35,19,10,6,3,2,1,1],.leaf [68,35,19,10,6,3,2,1,1],.leaf [67,35,19,10,6,3,2,1,1],.leaf [66,35,19,10,6,3,2,1,1],.leaf [65,35,19,10,6,3,2,1,1],.leaf [64,35,19,10,6,3,2,1,1]],.node 6 [.leaf [68,34,19,10,6,3,2,1,1],.leaf [67,34,19,10,6,3,2,1,1],.leaf [66,34,19,10,6,3,2,1,1],.leaf [65,34,19,10,6,3,2,1,1],.leaf [64,34,19,10,6,3,2,1,1],.leaf [63,34,19,10,6,3,2,1,1],.leaf [62,34,19,10,6,3,2,1,1]],.node 6 [.leaf [68,35,19,10,6,3,2,1,1],.leaf [67,35,19,10,6,3,2,1,1],.leaf [66,35,19,10,6,3,2,1,1],.leaf [65,35,19,10,6,3,2,1,1],.leaf [64,35,19,10,6,3,2,1,1],.leaf [63,35,19,10,6,3,2,1,1],.leaf [64,35,19,10,6,3,2,1,1]]],.node 5 [.node 7 [.leaf [72,36,18,10,6,3,2,1,1],.leaf [71,36,18,10,6,3,2,1,1],.leaf [70,36,18,10,6,3,2,1,1],.leaf [69,36,18,10,6,3,2,1,1],.leaf [68,36,18,10,6,3,2,1,1],.leaf [67,36,18,10,6,3,2,1,1],.leaf [66,36,18,10,6,3,2,1,1],.leaf [65,36,18,10,6,3,2,1,1]],.node 7 [.leaf [70,35,18,10,6,3,2,1,1],.leaf [69,35,18,10,6,3,2,1,1],.leaf [68,35,18,10,6,3,2,1,1],.leaf [67,35,18,10,6,3,2,1,1],.leaf [66,35,18,10,6,3,2,1,1],.leaf [65,35,18,10,6,3,2,1,1],.leaf [64,35,18,10,6,3,2,1,1],.leaf [63,35,18,10,6,3,2,1,1]],.node 7 [.leaf [68,34,18,10,6,3,2,1,1],.leaf [67,34,18,10,6,3,2,1,1],.leaf [66,34,18,10,6,3,2,1,1],.leaf [65,34,18,10,6,3,2,1,1],.leaf [64,34,18,10,6,3,2,1,1],.leaf [63,34,18,10,6,3,2,1,1],.leaf [62,34,18,10,6,3,2,1,1],.leaf [63,34,18,10,6,3,2,1,1]],.node 7 [.leaf [66,33,18,10,6,3,2,1,1],.leaf [65,33,18,10,6,3,2,1,1],.leaf [64,33,18,10,6,3,2,1,1],.leaf [63,33,18,10,6,3,2,1,1],.leaf [62,33,18,10,6,3,2,1,1],.leaf [61,33,18,10,6,3,2,1,1],.leaf [62,33,18,10,6,3,2,1,1],.leaf [63,33,18,10,6,3,2,1,1]],.node 7 [.leaf [66,34,18,10,6,3,2,1,1],.leaf [65,34,18,10,6,3,2,1,1],.leaf [64,34,18,10,6,3,2,1,1],.leaf [63,34,18,10,6,3,2,1,1],.leaf [62,34,18,10,6,3,2,1,1],.leaf [63,34,18,10,6,3,2,1,1],.leaf [64,34,18,10,6,3,2,1,1],.leaf [65,34,18,10,6,3,2,1,1]],.node 7 [.leaf [66,35,18,10,6,3,2,1,1],.leaf [65,35,18,10,6,3,2,1,1],.leaf [64,35,18,10,6,3,2,1,1],.leaf [63,35,18,10,6,3,2,1,1],.leaf [64,35,18,10,6,3,2,1,1],.leaf [65,35,18,10,6,3,2,1,1],.leaf [66,35,18,10,6,3,2,1,1],.leaf [67,35,18,10,6,3,2,1,1]]]]],.node 2 [.node 3 [.node 3 [.node 5 [.leaf [80,40,20,10,5,3,2,1,1],.leaf [79,40,20,10,5,3,2,1,1],.leaf [78,40,20,10,5,3,2,1,1],.leaf [77,40,20,10,5,3,2,1,1],.leaf [76,40,20,10,5,3,2,1,1],.leaf [75,40,20,10,5,3,2,1,1]],.node 5 [.leaf [78,39,20,10,5,3,2,1,1],.leaf [77,39,20,10,5,3,2,1,1],.leaf [76,39,20,10,5,3,2,1,1],.leaf [75,39,20,10,5,3,2,1,1],.leaf [74,39,20,10,5,3,2,1,1],.leaf [73,39,20,10,5,3,2,1,1]],.node 5 [.leaf [76,38,20,10,5,3,2,1,1],.leaf [75,38,20,10,5,3,2,1,1],.leaf [74,38,20,10,5,3,2,1,1],.leaf [73,38,20,10,5,3,2,1,1],.leaf [72,38,20,10,5,3,2,1,1],.leaf [71,38,20,10,5,3,2,1,1]],.node 5 [.leaf [74,37,20,10,5,3,2,1,1],.leaf [73,37,20,10,5,3,2,1,1],.leaf [72,37,20,10,5,3,2,1,1],.leaf [71,37,20,10,5,3,2,1,1],.leaf [70,37,20,10,5,3,2,1,1],.leaf [69,37,20,10,5,3,2,1,1]]],.node 3 [.node 6 [.leaf [76,38,19,10,5,3,2,1,1],.leaf [75,38,19,10,5,3,2,1,1],.leaf [74,38,19,10,5,3,2,1,1],.leaf [73,38,19,10,5,3,2,1,1],.leaf [72,38,19,10,5,3,2,1,1],.leaf [71,38,19,10,5,3,2,1,1],.leaf [70,38,19,10,5,3,2,1,1]],.node 6 [.leaf [74,37,19,10,5,3,2,1,1],.leaf [73,37,19,10,5,3,2,1,1],.leaf [72,37,19,10,5,3,2,1,1],.leaf [71,37,19,10,5,3,2,1,1],.leaf [70,37,19,10,5,3,2,1,1],.leaf [69,37,19,10,5,3,2,1,1],.leaf [68,37,19,10,5,3,2,1,1]],.node 6 [.leaf [72,36,19,10,5,3,2,1,1],.leaf [71,36,19,10,5,3,2,1,1],.leaf [70,36,19,10,5,3,2,1,1],.leaf [69,36,19,10,5,3,2,1,1],.leaf [68,36,19,10,5,3,2,1,1],.leaf [67,36,19,10,5,3,2,1,1],.leaf [66,36,19,10,5,3,2,1,1]],.node 6 [.leaf [70,35,19,10,5,3,2,1,1],.leaf [69,35,19,10,5,3,2,1,1],.leaf [68,35,19,10,5,3,2,1,1],.leaf [67,35,19,10,5,3,2,1,1],.leaf [66,35,19,10,5,3,2,1,1],.leaf [65,35,19,10,5,3,2,1,1],.leaf [64,35,19,10,5,3,2,1,1]]],.node 3 [.node 7 [.leaf [72,36,18,10,5,3,2,1,1],.leaf [71,36,18,10,5,3,2,1,1],.leaf [70,36,18,10,5,3,2,1,1],.leaf [69,36,18,10,5,3,2,1,1],.leaf [68,36,18,10,5,3,2,1,1],.leaf [67,36,18,10,5,3,2,1,1],.leaf [66,36,18,10,5,3,2,1,1],.leaf [65,36,18,10,5,3,2,1,1]],.node 7 [.leaf [70,35,18,10,5,3,2,1,1],.leaf [69,35,18,10,5,3,2,1,1],.leaf [68,35,18,10,5,3,2,1,1],.leaf [67,35,18,10,5,3,2,1,1],.leaf [66,35,18,10,5,3,2,1,1],.leaf [65,35,18,10,5,3,2,1,1],.leaf [64,35,18,10,5,3,2,1,1],.leaf [63,35,18,10,5,3,2,1,1]],.node 7 [.leaf [68,34,18,10,5,3,2,1,1],.leaf [67,34,18,10,5,3,2,1,1],.leaf [66,34,18,10,5,3,2,1,1],.leaf [65,34,18,10,5,3,2,1,1],.leaf [64,34,18,10,5,3,2,1,1],.leaf [63,34,18,10,5,3,2,1,1],.leaf [62,34,18,10,5,3,2,1,1],.leaf [62,34,18,10,5,3,2,1,1]],.node 7 [.leaf [66,33,18,10,5,3,2,1,1],.leaf [65,33,18,10,5,3,2,1,1],.leaf [64,33,18,10,5,3,2,1,1],.leaf [63,33,18,10,5,3,2,1,1],.leaf [62,33,18,10,5,3,2,1,1],.leaf [61,33,18,10,5,3,2,1,1],.leaf [61,33,18,10,5,3,2,1,1],.leaf [62,33,18,10,5,3,2,1,1]]],.node 3 [.node 8 [.leaf [70,35,18,10,5,3,2,1,1],.leaf [69,35,18,10,5,3,2,1,1],.leaf [68,35,18,10,5,3,2,1,1],.leaf [67,35,18,10,5,3,2,1,1],.leaf [66,35,18,10,5,3,2,1,1],.leaf [65,35,18,10,5,3,2,1,1],.leaf [64,35,18,10,5,3,2,1,1],.leaf [63,35,18,10,5,3,2,1,1],.leaf [64,35,18,10,5,3,2,1,1]],.node 8 [.leaf [68,34,18,10,5,3,2,1,1],.leaf [67,34,18,10,5,3,2,1,1],.leaf [66,34,18,10,5,3,2,1,1],.leaf [65,34,18,10,5,3,2,1,1],.leaf [64,34,18,10,5,3,2,1,1],.leaf [63,34,18,10,5,3,2,1,1],.leaf [62,34,18,10,5,3,2,1,1],.leaf [63,34,18,10,5,3,2,1,1],.leaf [64,34,18,10,5,3,2,1,1]],.node 8 [.leaf [66,33,18,10,5,3,2,1,1],.leaf [65,33,18,10,5,3,2,1,1],.leaf [64,33,18,10,5,3,2,1,1],.leaf [63,33,18,10,5,3,2,1,1],.leaf [62,33,18,10,5,3,2,1,1],.leaf [61,33,18,10,5,3,2,1,1],.leaf [62,33,18,10,5,3,2,1,1],.leaf [63,33,18,10,5,3,2,1,1],.leaf [64,33,18,10,5,3,2,1,1]],.node 8 [.leaf [64,32,18,10,5,3,2,1,1],.leaf [63,32,18,10,5,3,2,1,1],.leaf [62,32,18,10,5,3,2,1,1],.leaf [61,32,18,10,5,3,2,1,1],.leaf [60,32,18,10,5,3,2,1,1],.leaf [61,32,18,10,5,3,2,1,1],.leaf [62,32,18,10,5,3,2,1,1],.leaf [63,32,18,10,5,3,2,1,1],.leaf [64,32,18,10,5,3,2,1,1]]]],.node 3 [.node 4 [.node 5 [.leaf [72,36,18,9,5,3,2,1,1],.leaf [71,36,18,9,5,3,2,1,1],.leaf [70,36,18,9,5,3,2,1,1],.leaf [69,36,18,9,5,3,2,1,1],.leaf [68,36,18,9,5,3,2,1,1],.leaf [67,36,18,9,5,3,2,1,1]],.node 5 [.leaf [70,35,18,9,5,3,2,1,1],.leaf [69,35,18,9,5,3,2,1,1],.leaf [68,35,18,9,5,3,2,1,1],.leaf [67,35,18,9,5,3,2,1,1],.leaf [66,35,18,9,5,3,2,1,1],.leaf [65,35,18,9,5,3,2,1,1]],.node 5 [.leaf [68,34,18,9,5,3,2,1,1],.leaf [67,34,18,9,5,3,2,1,1],.leaf [66,34,18,9,5,3,2,1,1],.leaf [65,34,18,9,5,3,2,1,1],.leaf [64,34,18,9,5,3,2,1,1],.leaf [63,34,18,9,5,3,2,1,1]],.node 5 [.leaf [66,33,18,9,5,3,2,1,1],.leaf [65,33,18,9,5,3,2,1,1],.leaf [64,33,18,9,5,3,2,1,1],.leaf [63,33,18,9,5,3,2,1,1],.leaf [62,33,18,9,5,3,2,1,1],.leaf [61,33,18,9,5,3,2,1,1]],.node 5 [.leaf [64,32,18,9,5,3,2,1,1],.leaf [63,32,18,9,5,3,2,1,1],.leaf [62,32,18,9,5,3,2,1,1],.leaf [61,32,18,9,5,3,2,1,1],.leaf [60,32,18,9,5,3,2,1,1],.leaf [59,32,18,9,5,3,2,1,1]]],.node 4 [.node 6 [.leaf [68,34,17,9,5,3,2,1,1],.leaf [67,34,17,9,5,3,2,1,1],.leaf [66,34,17,9,5,3,2,1,1],.leaf [65,34,17,9,5,3,2,1,1],.leaf [64,34,17,9,5,3,2,1,1],.leaf [63,34,17,9,5,3,2,1,1],.leaf [62,34,17,9,5,3,2,1,1]],.node 6 [.leaf [66,33,17,9,5,3,2,1,1],.leaf [65,33,17,9,5,3,2,1,1],.leaf [64,33,17,9,5,3,2,1,1],.leaf [63,33,17,9,5,3,2,1,1],.leaf [62,33,17,9,5,3,2,1,1],.leaf [61,33,17,9,5,3,2,1,1],.leaf [60,33,17,9,5,3,2,1,1]],.node 6 [.leaf [64,32,17,9,5,3,2,1,1],.leaf [63,32,17,9,5,3,2,1,1],.leaf [62,32,17,9,5,3,2,1,1],.leaf [61,32,17,9,5,3,2,1,1],.leaf [60,32,17,9,5,3,2,1,1],.leaf [59,32,17,9,5,3,2,1,1],.leaf [59,32,17,9,5,3,2,1,1]],.node 6 [.leaf [62,31,17,9,5,3,2,1,1],.leaf [61,31,17,9,5,3,2,1,1],.leaf [60,31,17,9,5,3,2,1,1],.leaf [59,31,17,9,5,3,2,1,1],.leaf [58,31,17,9,5,3,2,1,1],.leaf [58,31,17,9,5,3,2,1,1],.leaf [59,31,17,9,5,3,2,1,1]],.node 6 [.leaf [62,32,17,9,5,3,2,1,1],.leaf [61,32,17,9,5,3,2,1,1],.leaf [60,32,17,9,5,3,2,1,1],.leaf [59,32,17,9,5,3,2,1,1],.leaf [59,32,17,9,5,3,2,1,1],.leaf [60,32,17,9,5,3,2,1,1],.leaf [61,32,17,9,5,3,2,1,1]]],.node 4 [.node 7 [.leaf [66,33,17,9,5,3,2,1,1],.leaf [65,33,17,9,5,3,2,1,1],.leaf [64,33,17,9,5,3,2,1,1],.leaf [63,33,17,9,5,3,2,1,1],.leaf [62,33,17,9,5,3,2,1,1],.leaf [61,33,17,9,5,3,2,1,1],.leaf [60,33,17,9,5,3,2,1,1],.leaf [61,33,17,9,5,3,2,1,1]],.node 7 [.leaf [64,32,17,9,5,3,2,1,1],.leaf [63,32,17,9,5,3,2,1,1],.leaf [62,32,17,9,5,3,2,1,1],.leaf [61,32,17,9,5,3,2,1,1],.leaf [60,32,17,9,5,3,2,1,1],.leaf [59,32,17,9,5,3,2,1,1],.leaf [60,32,17,9,5,3,2,1,1],.leaf [61,32,17,9,5,3,2,1,1]],.node 7 [.leaf [62,31,17,9,5,3,2,1,1],.leaf [61,31,17,9,5,3,2,1,1],.leaf [60,31,17,9,5,3,2,1,1],.leaf [59,31,17,9,5,3,2,1,1],.leaf [58,31,17,9,5,3,2,1,1],.leaf [59,31,17,9,5,3,2,1,1],.leaf [60,31,17,9,5,3,2,1,1],.leaf [61,31,17,9,5,3,2,1,1]],.node 7 [.leaf [62,32,17,9,5,3,2,1,1],.leaf [61,32,17,9,5,3,2,1,1],.leaf [60,32,17,9,5,3,2,1,1],.leaf [59,32,17,9,5,3,2,1,1],.leaf [60,32,17,9,5,3,2,1,1],.leaf [61,32,17,9,5,3,2,1,1],.leaf [62,32,17,9,5,3,2,1,1],.leaf [63,32,17,9,5,3,2,1,1]],.node 7 [.leaf [62,33,17,9,5,3,2,1,1],.leaf [61,33,17,9,5,3,2,1,1],.leaf [60,33,17,9,5,3,2,1,1],.leaf [61,33,17,9,5,3,2,1,1],.leaf [62,33,17,9,5,3,2,1,1],.leaf [63,33,17,9,5,3,2,1,1],.leaf [64,33,17,9,5,3,2,1,1],.leaf [65,33,17,9,5,3,2,1,1]]],.node 4 [.node 8 [.leaf [66,33,18,9,5,3,2,1,1],.leaf [65,33,18,9,5,3,2,1,1],.leaf [64,33,18,9,5,3,2,1,1],.leaf [63,33,18,9,5,3,2,1,1],.leaf [62,33,18,9,5,3,2,1,1],.leaf [61,33,18,9,5,3,2,1,1],.leaf [62,33,18,9,5,3,2,1,1],.leaf [63,33,18,9,5,3,2,1,1],.leaf [64,33,18,9,5,3,2,1,1]],.node 8 [.leaf [64,32,18,9,5,3,2,1,1],.leaf [63,32,18,9,5,3,2,1,1],.leaf [62,32,18,9,5,3,2,1,1],.leaf [61,32,18,9,5,3,2,1,1],.leaf [60,32,18,9,5,3,2,1,1],.leaf [61,32,18,9,5,3,2,1,1],.leaf [62,32,18,9,5,3,2,1,1],.leaf [63,32,18,9,5,3,2,1,1],.leaf [64,32,18,9,5,3,2,1,1]],.node 8 [.leaf [64,33,18,9,5,3,2,1,1],.leaf [63,33,18,9,5,3,2,1,1],.leaf [62,33,18,9,5,3,2,1,1],.leaf [61,33,18,9,5,3,2,1,1],.leaf [62,33,18,9,5,3,2,1,1],.leaf [63,33,18,9,5,3,2,1,1],.leaf [64,33,18,9,5,3,2,1,1],.leaf [65,33,18,9,5,3,2,1,1],.leaf [66,33,18,9,5,3,2,1,1]],.node 8 [.leaf [64,34,18,9,5,3,2,1,1],.leaf [63,34,18,9,5,3,2,1,1],.leaf [62,34,18,9,5,3,2,1,1],.leaf [63,34,18,9,5,3,2,1,1],.leaf [64,34,18,9,5,3,2,1,1],.leaf [65,34,18,9,5,3,2,1,1],.leaf [66,34,18,9,5,3,2,1,1],.leaf [67,34,18,9,5,3,2,1,1],.leaf [68,34,18,9,5,3,2,1,1]],.node 8 [.leaf [64,35,18,9,5,3,2,1,1],.leaf [63,35,18,9,5,3,2,1,1],.leaf [64,35,18,9,5,3,2,1,1],.leaf [65,35,18,9,5,3,2,1,1],.leaf [66,35,18,9,5,3,2,1,1],.leaf [67,35,18,9,5,3,2,1,1],.leaf [68,35,18,9,5,3,2,1,1],.leaf [69,35,18,9,5,3,2,1,1],.leaf [70,35,18,9,5,3,2,1,1]]]],.node 3 [.node 5 [.node 5 [.leaf [70,36,18,10,5,3,2,1,1],.leaf [69,36,18,10,5,3,2,1,1],.leaf [68,36,18,10,5,3,2,1,1],.leaf [67,36,18,10,5,3,2,1,1],.leaf [66,36,18,10,5,3,2,1,1],.leaf [65,36,18,10,5,3,2,1,1]],.node 5 [.leaf [68,35,18,10,5,3,2,1,1],.leaf [67,35,18,10,5,3,2,1,1],.leaf [66,35,18,10,5,3,2,1,1],.leaf [65,35,18,10,5,3,2,1,1],.leaf [64,35,18,10,5,3,2,1,1],.leaf [63,35,18,10,5,3,2,1,1]],.node 5 [.leaf [66,34,18,10,5,3,2,1,1],.leaf [65,34,18,10,5,3,2,1,1],.leaf [64,34,18,10,5,3,2,1,1],.leaf [63,34,18,10,5,3,2,1,1],.leaf [62,34,18,10,5,3,2,1,1],.leaf [62,34,18,10,5,3,2,1,1]],.node 5 [.leaf [64,33,18,10,5,3,2,1,1],.leaf [63,33,18,10,5,3,2,1,1],.leaf [62,33,18,10,5,3,2,1,1],.leaf [61,33,18,10,5,3,2,1,1],.leaf [61,33,18,10,5,3,2,1,1],.leaf [62,33,18,10,5,3,2,1,1]],.node 5 [.leaf [64,34,18,10,5,3,2,1,1],.leaf [63,34,18,10,5,3,2,1,1],.leaf [62,34,18,10,5,3,2,1,1],.leaf [62,34,18,10,5,3,2,1,1],.leaf [63,34,18,10,5,3,2,1,1],.leaf [64,34,18,10,5,3,2,1,1]],.node 5 [.leaf [64,35,18,10,5,3,2,1,1],.leaf [63,35,18,10,5,3,2,1,1],.leaf [63,35,18,10,5,3,2,1,1],.leaf [64,35,18,10,5,3,2,1,1],.leaf [65,35,18,10,5,3,2,1,1],.leaf [66,35,18,10,5,3,2,1,1]]],.node 5 [.node 6 [.leaf [68,35,18,10,5,3,2,1,1],.leaf [67,35,18,10,5,3,2,1,1],.leaf [66,35,18,10,5,3,2,1,1],.leaf [65,35,18,10,5,3,2,1,1],.leaf [64,35,18,10,5,3,2,1,1],.leaf [63,35,18,10,5,3,2,1,1],.leaf [64,35,18,10,5,3,2,1,1]],.node 6 [.leaf [66,34,18,10,5,3,2,1,1],.leaf [65,34,18,10,5,3,2,1,1],.leaf [64,34,18,10,5,3,2,1,1],.leaf [63,34,18,10,5,3,2,1,1],.leaf [62,34,18,10,5,3,2,1,1],.leaf [63,34,18,10,5,3,2,1,1],.leaf [64,34,18,10,5,3,2,1,1]],.node 6 [.leaf [64,33,18,10,5,3,2,1,1],.leaf [63,33,18,10,5,3,2,1,1],.leaf [62,33,18,10,5,3,2,1,1],.leaf [61,33,18,10,5,3,2,1,1],.leaf [62,33,18,10,5,3,2,1,1],.leaf [63,33,18,10,5,3,2,1,1],.leaf [64,33,18,10,5,3,2,1,1]],.node 6 [.leaf [64,34,18,10,5,3,2,1,1],.leaf [63,34,18,10,5,3,2,1,1],.leaf [62,34,18,10,5,3,2,1,1],.leaf [63,34,18,10,5,3,2,1,1],.leaf [64,34,18,10,5,3,2,1,1],.leaf [65,34,18,10,5,3,2,1,1],.leaf [66,34,18,10,5,3,2,1,1]],.node 6 [.leaf [64,35,18,10,5,3,2,1,1],.leaf [63,35,18,10,5,3,2,1,1],.leaf [64,35,18,10,5,3,2,1,1],.leaf [65,35,18,10,5,3,2,1,1],.leaf [66,35,18,10,5,3,2,1,1],.leaf [67,35,18,10,5,3,2,1,1],.leaf [68,35,18,10,5,3,2,1,1]],.node 6 [.leaf [64,36,18,10,5,3,2,1,1],.leaf [65,36,18,10,5,3,2,1,1],.leaf [66,36,18,10,5,3,2,1,1],.leaf [67,36,18,10,5,3,2,1,1],.leaf [68,36,18,10,5,3,2,1,1],.leaf [69,36,18,10,5,3,2,1,1],.leaf [70,36,18,10,5,3,2,1,1]]],.node 5 [.node 7 [.leaf [68,35,19,10,5,3,2,1,1],.leaf [67,35,19,10,5,3,2,1,1],.leaf [66,35,19,10,5,3,2,1,1],.leaf [65,35,19,10,5,3,2,1,1],.leaf [64,35,19,10,5,3,2,1,1],.leaf [65,35,19,10,5,3,2,1,1],.leaf [66,35,19,10,5,3,2,1,1],.leaf [67,35,19,10,5,3,2,1,1]],.node 7 [.leaf [66,34,19,10,5,3,2,1,1],.leaf [65,34,19,10,5,3,2,1,1],.leaf [64,34,19,10,5,3,2,1,1],.leaf [63,34,19,10,5,3,2,1,1],.leaf [64,34,19,10,5,3,2,1,1],.leaf [65,34,19,10,5,3,2,1,1],.leaf [66,34,19,10,5,3,2,1,1],.leaf [67,34,19,10,5,3,2,1,1]],.node 7 [.leaf [66,35,19,10,5,3,2,1,1],.leaf [65,35,19,10,5,3,2,1,1],.leaf [64,35,19,10,5,3,2,1,1],.leaf [65,35,19,10,5,3,2,1,1],.leaf [66,35,19,10,5,3,2,1,1],.leaf [67,35,19,10,5,3,2,1,1],.leaf [68,35,19,10,5,3,2,1,1],.leaf [69,35,19,10,5,3,2,1,1]],.node 7 [.leaf [66,36,19,10,5,3,2,1,1],.leaf [65,36,19,10,5,3,2,1,1],.leaf [66,36,19,10,5,3,2,1,1],.leaf [67,36,19,10,5,3,2,1,1],.leaf [68,36,19,10,5,3,2,1,1],.leaf [69,36,19,10,5,3,2,1,1],.leaf [70,36,19,10,5,3,2,1,1],.leaf [71,36,19,10,5,3,2,1,1]],.node 7 [.leaf [66,37,19,10,5,3,2,1,1],.leaf [67,37,19,10,5,3,2,1,1],.leaf [68,37,19,10,5,3,2,1,1],.leaf [69,37,19,10,5,3,2,1,1],.leaf [70,37,19,10,5,3,2,1,1],.leaf [71,37,19,10,5,3,2,1,1],.leaf [72,37,19,10,5,3,2,1,1],.leaf [73,37,19,10,5,3,2,1,1]],.node 7 [.leaf [68,38,19,10,5,3,2,1,1],.leaf [69,38,19,10,5,3,2,1,1],.leaf [70,38,19,10,5,3,2,1,1],.leaf [71,38,19,10,5,3,2,1,1],.leaf [72,38,19,10,5,3,2,1,1],.leaf [73,38,19,10,5,3,2,1,1],.leaf [74,38,19,10,5,3,2,1,1],.leaf [75,38,19,10,5,3,2,1,1]]],.node 5 [.node 8 [.leaf [68,35,20,10,5,3,2,1,1],.leaf [67,35,20,10,5,3,2,1,1],.leaf [66,35,20,10,5,3,2,1,1],.leaf [65,35,20,10,5,3,2,1,1],.leaf [66,35,20,10,5,3,2,1,1],.leaf [67,35,20,10,5,3,2,1,1],.leaf [68,35,20,10,5,3,2,1,1],.leaf [69,35,20,10,5,3,2,1,1],.leaf [70,35,20,10,5,3,2,1,1]],.node 8 [.leaf [68,36,20,10,5,3,2,1,1],.leaf [67,36,20,10,5,3,2,1,1],.leaf [66,36,20,10,5,3,2,1,1],.leaf [67,36,20,10,5,3,2,1,1],.leaf [68,36,20,10,5,3,2,1,1],.leaf [69,36,20,10,5,3,2,1,1],.leaf [70,36,20,10,5,3,2,1,1],.leaf [71,36,20,10,5,3,2,1,1],.leaf [72,36,20,10,5,3,2,1,1]],.node 8 [.leaf [68,37,20,10,5,3,2,1,1],.leaf [67,37,20,10,5,3,2,1,1],.leaf [68,37,20,10,5,3,2,1,1],.leaf [69,37,20,10,5,3,2,1,1],.leaf [70,37,20,10,5,3,2,1,1],.leaf [71,37,20,10,5,3,2,1,1],.leaf [72,37,20,10,5,3,2,1,1],.leaf [73,37,20,10,5,3,2,1,1],.leaf [74,37,20,10,5,3,2,1,1]],.node 8 [.leaf [68,38,20,10,5,3,2,1,1],.leaf [69,38,20,10,5,3,2,1,1],.leaf [70,38,20,10,5,3,2,1,1],.leaf [71,38,20,10,5,3,2,1,1],.leaf [72,38,20,10,5,3,2,1,1],.leaf [73,38,20,10,5,3,2,1,1],.leaf [74,38,20,10,5,3,2,1,1],.leaf [75,38,20,10,5,3,2,1,1],.leaf [76,38,20,10,5,3,2,1,1]],.node 8 [.leaf [70,39,20,10,5,3,2,1,1],.leaf [71,39,20,10,5,3,2,1,1],.leaf [72,39,20,10,5,3,2,1,1],.leaf [73,39,20,10,5,3,2,1,1],.leaf [74,39,20,10,5,3,2,1,1],.leaf [75,39,20,10,5,3,2,1,1],.leaf [76,39,20,10,5,3,2,1,1],.leaf [77,39,20,10,5,3,2,1,1],.leaf [78,39,20,10,5,3,2,1,1]],.node 8 [.leaf [72,40,20,10,5,3,2,1,1],.leaf [73,40,20,10,5,3,2,1,1],.leaf [74,40,20,10,5,3,2,1,1],.leaf [75,40,20,10,5,3,2,1,1],.leaf [76,40,20,10,5,3,2,1,1],.leaf [77,40,20,10,5,3,2,1,1],.leaf [78,40,20,10,5,3,2,1,1],.leaf [79,40,20,10,5,3,2,1,1],.leaf [80,40,20,10,5,3,2,1,1]]]]]]]

public theorem upperBound_17 : UpperBound 17 1705 :=
  upperBound_of_certTree 17 1705 certTree_17 (by omega) (by decide)

end LeapsInBounds.Proofs.NonOverlappingExactUpper
