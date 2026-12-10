module

public import LeapsInBounds.Proofs.BookRamsey51031.NearTight

/-!
# R(B_5, B_10) <= 31: histograms excluded by plain counting

For a degree histogram over `vals = [10, …, 18]` write `delta = degree - 14`, `k_delta` for the counts,
`sigma = ∑ k delta`, `Q = ∑ k delta^2` and `T = 62 + sigma - 3 Q`, the total of the row deficits (`rho_total`).
For a vertex `u` with excess `a`, `rho_u = 2 + sigma - 2 a - a^2 - 2 S_u` (`rho5`), where the sum `S_u` of the
excesses over the red neighbours of `u` lies between `neg - min(a, 0)` and `pos - max(a, 0)`, the sums of the
negative and positive excesses of all vertices (`nbS_le'`, `nbS_ge'`). With `rho_u >= 0` this gives
`lo(a) <= rho_u <= hi(a)` (`rho_lo`, `rho_hi`). `plainCheck` accepts a histogram if

* B. some class `a` that occurs has `hi(a) < lo(a)`; or
* C. `need = ∑ k_a lo(a) > T`; or
* D. `k_0 > 0`, `lo(0) = 0` and `k_0 - ⌊(T - need)/2⌋ >= 10`: a vertex of degree `14` that is not tight has an
  even row deficit, hence at least `2`, so at least that many vertices are tight, and the second trace inequality
  fails for every `18 <= m <= 30` (`near_false`).

(`T < 0` is the special case `need = 0` of C.) `plain_sound` proves that an accepted histogram does not occur;
`plain_ok` applies it to the 381 histograms of `plainList`, checked by one kernel evaluation (`plain_all`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

/-- The sum of `f 0, …, f 8`, written out (the kernel evaluates it directly). -/
def s9 (f : ℕ → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

theorem s9_eq (f : ℕ → ℤ) : s9 f = ∑ i ∈ range 9, f i := by
  simp [s9, sum_range_succ]

/-- The count of degree `10 + i`. -/
def kz (hv : List ℕ) (i : ℕ) : ℤ := (hv.getD i 0 : ℤ)

/-- The excess `10 + i - 14` of class `i`. -/
def dz (i : ℕ) : ℤ := ((10 + i : ℕ) : ℤ) - 14

def sgmH (hv : List ℕ) : ℤ := s9 (fun i => dz i * kz hv i)
def QH (hv : List ℕ) : ℤ := s9 (fun i => dz i ^ 2 * kz hv i)
def posH (hv : List ℕ) : ℤ := s9 (fun i => max (dz i) 0 * kz hv i)
def negH (hv : List ℕ) : ℤ := s9 (fun i => min (dz i) 0 * kz hv i)
def totH (hv : List ℕ) : ℤ := 62 + sgmH hv - 3 * QH hv
def baseH (hv : List ℕ) (a : ℤ) : ℤ := 2 + sgmH hv - 2 * a - a ^ 2
def loH (hv : List ℕ) (a : ℤ) : ℤ := max (baseH hv a - 2 * (posH hv - max a 0)) 0
def hiH (hv : List ℕ) (a : ℤ) : ℤ := baseH hv a - 2 * (negH hv - min a 0)
def needH (hv : List ℕ) : ℤ := s9 (fun i => loH hv (dz i) * kz hv i)

/-- Rule B: a class that occurs has an empty range for its row deficit. -/
def checkB (hv : List ℕ) : Bool :=
  (List.range 9).any (fun i => decide (0 < kz hv i) && decide (hiH hv (dz i) < loH hv (dz i)))

/-- Rule C: the lower bounds exceed the total row deficit. -/
def checkC (hv : List ℕ) : Bool := decide (totH hv < needH hv)

/-- Rule D: at least ten tight vertices, and the second trace inequality fails for `18 <= m <= 30`. -/
def checkD (hv : List ℕ) : Bool :=
  decide (0 < kz hv 4) && decide (loH hv 0 = 0) && decide (10 ≤ kz hv 4 - (totH hv - needH hv) / 2) &&
    (List.range' 18 13).all (fun m => !decide (SecondIneq (sgmH hv) (QH hv) m))

def plainCheck (hv : List ℕ) : Bool := checkB hv || checkC hv || checkD hv

section Sound
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (hv : List ℕ)
  (hcount : ∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0)
  (hdeg : ∀ u, G.degree u ∈ vals)

include hcount hdeg in
/-- Sums over the vertices of a function of the excess, by the histogram. -/
theorem sum_dl (g : ℤ → ℤ) : ∑ u, g (dl G 14 u) = s9 (fun i => g (dz i) * kz hv i) := by
  rw [s9_eq]
  have h := hist_sum G hv hcount hdeg (fun d => g ((d : ℤ) - 14))
  simp only [dl_deg]
  exact h

include hcount in
/-- Every vertex lies in a class that occurs. -/
theorem class_of (hdeg : ∀ u, G.degree u ∈ vals) (u : Fin Cell.N) :
    ∃ i < 9, dl G 14 u = dz i ∧ 0 < kz hv i := by
  have hm := hdeg u
  have hlt : G.degree u - 10 < 9 ∧ 10 ≤ G.degree u := by
    simp only [vals, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  refine ⟨G.degree u - 10, hlt.1, ?_, ?_⟩
  · rw [dl_deg, dz]
    congr 2
    omega
  · rw [kz, ← count_at G hv hcount _ hlt.1]
    have : 10 + (G.degree u - 10) = G.degree u := by omega
    rw [this]
    exact_mod_cast card_pos.mpr ⟨u, by simp⟩

theorem nbS_le' (u : Fin Cell.N) : nbS G 14 u ≤ (∑ w, max (dl G 14 w) 0) - max (dl G 14 u) 0 := by
  have pt : ∀ w, ar G u w * dl G 14 w ≤ max (dl G 14 w) 0 - (if w = u then max (dl G 14 u) 0 else 0) := by
    intro w
    by_cases h : w = u
    · subst h
      simp [ar_self]
    · simp only [h, ↓reduceIte, sub_zero]
      rcases ar_zero_or_one G u w with a | a <;> rw [a]
      · simp
      · simp
  have := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  rw [sum_sub_distrib, sum_ite_eq'] at this
  simpa [nbS] using this

theorem nbS_ge' (u : Fin Cell.N) : (∑ w, min (dl G 14 w) 0) - min (dl G 14 u) 0 ≤ nbS G 14 u := by
  have pt : ∀ w, min (dl G 14 w) 0 - (if w = u then min (dl G 14 u) 0 else 0) ≤ ar G u w * dl G 14 w := by
    intro w
    by_cases h : w = u
    · subst h
      simp [ar_self]
    · simp only [h, ↓reduceIte, sub_zero]
      rcases ar_zero_or_one G u w with a | a <;> rw [a]
      · simp
      · simp
  have := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  rw [sum_sub_distrib, sum_ite_eq'] at this
  simpa [nbS] using this

include hcount hdeg in
theorem sgm_H : sgm G 14 = sgmH hv := by
  rw [sgmH, ← sum_dl G hv hcount hdeg (fun a => a)]
  rfl

include hcount hdeg in
theorem Qs_H : Qs G = QH hv := by
  rw [QH, ← sum_dl G hv hcount hdeg (fun a => a ^ 2)]
  rfl

include hcount hdeg in
theorem rho_lo (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (u : Fin Cell.N) :
    loH hv (dl G 14 u) ≤ rhoAct G u := by
  have r := rho5 G u
  have b := nbS_le' G u
  have e : ∑ w, max (dl G 14 w) 0 = posH hv := by rw [posH, ← sum_dl G hv hcount hdeg (fun a => max a 0)]
  rw [e] at b
  rw [sgm_H G hv hcount hdeg] at r
  apply max_le
  · rw [baseH, r]; linarith
  · exact rhoAct_nonneg G red blue u

include hcount hdeg in
theorem rho_hi (u : Fin Cell.N) : rhoAct G u ≤ hiH hv (dl G 14 u) := by
  have r := rho5 G u
  have b := nbS_ge' G u
  have e : ∑ w, min (dl G 14 w) 0 = negH hv := by rw [negH, ← sum_dl G hv hcount hdeg (fun a => min a 0)]
  rw [e] at b
  rw [sgm_H G hv hcount hdeg] at r
  rw [hiH, baseH, r]
  linarith

include hcount hdeg in
theorem rho_tot : ∑ u, rhoAct G u = totH hv := by
  rw [rho_total, totH, sgm_H G hv hcount hdeg, Qs_H G hv hcount hdeg]

include hcount hdeg in
theorem need_eq : ∑ u, loH hv (dl G 14 u) = needH hv := by
  rw [needH, ← sum_dl G hv hcount hdeg (fun a => loH hv a)]

end Sound

theorem plain_sound (hv : List ℕ) (h : plainCheck hv = true) : NoHist vals hv := by
  intro G _ red blue hdeg hcount
  have lo := rho_lo G hv hcount hdeg red blue
  have hi := rho_hi G hv hcount hdeg
  simp only [plainCheck, Bool.or_eq_true] at h
  rcases h with (hB | hC) | hD
  · -- rule B
    simp only [checkB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hB
    obtain ⟨i, hi9, hk, hlt⟩ := hB
    obtain ⟨u, hu⟩ : ∃ u, G.degree u = 10 + i := by
      have c := count_at G hv hcount i hi9
      have : 0 < #(univ.filter (fun u => G.degree u = 10 + i)) := by
        rw [c]
        have hk' : (0 : ℤ) < (hv.getD i 0 : ℤ) := hk
        exact_mod_cast hk'
      obtain ⟨u, hu⟩ := card_pos.mp this
      exact ⟨u, (mem_filter.mp hu).2⟩
    have du : dl G 14 u = dz i := by rw [dl_deg, dz, hu]
    have l := lo u
    have r := hi u
    rw [du] at l r
    linarith
  · -- rule C
    have hC' : totH hv < needH hv := of_decide_eq_true hC
    have s := sum_le_sum (fun u (_ : u ∈ univ) => lo u)
    rw [need_eq G hv hcount hdeg, rho_tot G hv hcount hdeg] at s
    exact absurd hC' (not_lt.mpr s)
  · -- rule D
    simp only [checkD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hD
    obtain ⟨⟨⟨hk, hl0⟩, h10⟩, hob⟩ := hD
    have tsum : ∑ u, (if Tight G 14 u then (1 : ℤ) else 0) = #(tightSet G) := by
      rw [tightSet, card_filter]; push_cast; rfl
    have zsum : ∑ u, (if dl G 14 u = 0 then (1 : ℤ) else 0) = kz hv 4 := by
      rw [kz, ← count_at G hv hcount 4 (by norm_num), card_filter]
      push_cast
      apply sum_congr rfl
      intro u _
      have : dl G 14 u = 0 ↔ G.degree u = 10 + 4 := by rw [dl_deg]; omega
      simp only [this]
    have pt : ∀ u, loH hv (dl G 14 u) + 2 * ((if dl G 14 u = 0 then 1 else 0) - (if Tight G 14 u then 1 else 0)) ≤
        rhoAct G u := by
      intro u
      by_cases tu : Tight G 14 u
      · have d0 : dl G 14 u = 0 := by simp [dl, tu.1]
        simp only [tu, d0, ↓reduceIte, sub_self, mul_zero, add_zero]
        rw [← d0]
        exact lo u
      · by_cases d0 : dl G 14 u = 0
        · have := rho_ge_two G red blue d0 tu
          simp only [tu, d0, ↓reduceIte, hl0]
          linarith
        · simp only [tu, d0, ↓reduceIte, sub_self, mul_zero, add_zero]
          exact lo u
    have s := sum_le_sum (fun u (_ : u ∈ univ) => pt u)
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, tsum, zsum, need_eq G hv hcount hdeg,
      rho_tot G hv hcount hdeg] at s
    have ht : 10 ≤ #(tightSet G) := by
      have : (10 : ℤ) ≤ #(tightSet G) := by omega
      exact_mod_cast this
    refine near_false G red blue (sgmH hv) (QH hv) (sgm_H G hv hcount hdeg) (Qs_H G hv hcount hdeg) ht ?_
    intro m h30 h18
    exact hob m (List.mem_range'_1.mpr ⟨h18, by omega⟩)

/-- The 381 histograms excluded by plain counting. -/
def plainList : List (List ℕ) := [
  [0, 2, 0, 0, 29, 0, 0, 0, 0], [0, 0, 0, 0, 25, 0, 6, 0, 0], [0, 0, 4, 0, 27, 0, 0, 0, 0], [1, 0, 0, 0, 30, 0, 0, 0, 0], [0, 0, 0, 0, 26, 0, 5, 0, 0], [0, 0, 0, 12, 19, 0, 0, 0, 0],
  [0, 0, 0, 0, 29, 0, 0, 2, 0], [0, 0, 0, 0, 30, 0, 0, 0, 1], [0, 0, 3, 0, 28, 0, 0, 0, 0], [0, 0, 0, 10, 21, 0, 0, 0, 0], [0, 0, 0, 0, 27, 0, 4, 0, 0], [0, 0, 0, 0, 28, 0, 3, 0, 0],
  [0, 0, 2, 0, 29, 0, 0, 0, 0], [0, 0, 0, 0, 29, 0, 2, 0, 0], [0, 0, 0, 0, 30, 0, 1, 0, 0], [1, 0, 0, 0, 29, 0, 1, 0, 0], [0, 0, 3, 0, 26, 0, 2, 0, 0], [1, 0, 0, 2, 28, 0, 0, 0, 0],
  [0, 0, 4, 0, 25, 2, 0, 0, 0], [0, 0, 1, 0, 29, 0, 0, 0, 1], [0, 0, 2, 0, 26, 0, 3, 0, 0], [0, 0, 3, 4, 24, 0, 0, 0, 0], [0, 0, 0, 2, 24, 0, 5, 0, 0], [0, 0, 0, 0, 22, 4, 5, 0, 0],
  [0, 0, 0, 0, 28, 0, 1, 2, 0], [1, 0, 0, 0, 28, 2, 0, 0, 0], [0, 0, 0, 2, 27, 0, 0, 2, 0], [0, 0, 0, 4, 23, 0, 4, 0, 0], [0, 0, 0, 0, 24, 6, 0, 0, 1], [0, 0, 0, 0, 25, 4, 0, 2, 0],
  [0, 1, 0, 0, 29, 0, 0, 1, 0], [0, 0, 1, 0, 26, 0, 4, 0, 0], [0, 0, 3, 0, 22, 6, 0, 0, 0], [0, 0, 0, 6, 22, 0, 3, 0, 0], [0, 0, 0, 0, 24, 2, 5, 0, 0], [0, 0, 0, 0, 29, 0, 1, 0, 1],
  [0, 0, 2, 6, 23, 0, 0, 0, 0], [0, 0, 3, 0, 27, 0, 1, 0, 0], [0, 0, 0, 2, 28, 0, 0, 0, 1], [0, 0, 0, 7, 23, 0, 0, 1, 0], [0, 0, 0, 8, 21, 0, 2, 0, 0], [0, 0, 0, 0, 21, 6, 4, 0, 0],
  [0, 0, 0, 0, 26, 4, 0, 0, 1], [0, 0, 0, 0, 27, 2, 0, 2, 0], [0, 1, 0, 5, 25, 0, 0, 0, 0], [0, 0, 3, 2, 26, 0, 0, 0, 0], [0, 0, 3, 0, 24, 4, 0, 0, 0], [0, 0, 0, 10, 20, 0, 1, 0, 0],
  [0, 0, 0, 0, 18, 10, 3, 0, 0], [0, 1, 0, 0, 21, 9, 0, 0, 0], [0, 0, 2, 0, 19, 10, 0, 0, 0], [0, 0, 2, 0, 27, 0, 2, 0, 0], [0, 0, 0, 2, 25, 0, 4, 0, 0], [0, 0, 0, 10, 17, 4, 0, 0, 0],
  [0, 0, 0, 0, 23, 4, 4, 0, 0], [0, 0, 0, 0, 28, 2, 0, 0, 1], [0, 0, 1, 8, 22, 0, 0, 0, 0], [0, 0, 3, 0, 26, 2, 0, 0, 0], [0, 0, 0, 4, 24, 0, 3, 0, 0], [0, 0, 0, 11, 19, 1, 0, 0, 0],
  [0, 0, 0, 0, 19, 11, 0, 1, 0], [0, 0, 0, 0, 20, 8, 3, 0, 0], [0, 1, 0, 0, 23, 7, 0, 0, 0], [0, 0, 1, 0, 27, 0, 3, 0, 0], [0, 0, 2, 4, 25, 0, 0, 0, 0], [0, 0, 2, 0, 21, 8, 0, 0, 0],
  [0, 0, 0, 5, 25, 0, 0, 1, 0], [0, 0, 0, 6, 23, 0, 2, 0, 0], [0, 0, 0, 10, 19, 2, 0, 0, 0], [0, 0, 0, 0, 25, 2, 4, 0, 0], [0, 1, 0, 3, 27, 0, 0, 0, 0], [0, 0, 0, 8, 22, 0, 1, 0, 0],
  [0, 0, 0, 0, 21, 9, 0, 1, 0], [0, 0, 0, 0, 22, 6, 3, 0, 0], [0, 1, 0, 0, 25, 5, 0, 0, 0], [0, 0, 2, 0, 23, 6, 0, 0, 0], [0, 0, 1, 6, 24, 0, 0, 0, 0], [0, 0, 2, 0, 28, 0, 1, 0, 0],
  [0, 0, 0, 2, 26, 0, 3, 0, 0], [0, 0, 0, 0, 23, 7, 0, 1, 0], [0, 0, 0, 0, 24, 4, 3, 0, 0], [0, 1, 0, 0, 27, 3, 0, 0, 0], [0, 0, 2, 2, 27, 0, 0, 0, 0], [0, 0, 2, 0, 25, 4, 0, 0, 0],
  [0, 0, 0, 3, 27, 0, 0, 1, 0], [0, 0, 0, 4, 25, 0, 2, 0, 0], [0, 1, 0, 1, 29, 0, 0, 0, 0], [0, 0, 1, 0, 28, 0, 2, 0, 0], [0, 0, 0, 6, 24, 0, 1, 0, 0], [0, 0, 0, 0, 25, 5, 0, 1, 0],
  [0, 0, 0, 0, 26, 2, 3, 0, 0], [0, 1, 0, 0, 29, 1, 0, 0, 0], [0, 0, 2, 0, 27, 2, 0, 0, 0], [0, 0, 1, 4, 26, 0, 0, 0, 0], [0, 0, 0, 0, 27, 3, 0, 1, 0], [0, 0, 0, 1, 29, 0, 0, 1, 0],
  [0, 0, 0, 2, 27, 0, 2, 0, 0], [0, 0, 0, 0, 29, 1, 0, 1, 0], [0, 0, 1, 0, 29, 0, 1, 0, 0], [0, 0, 0, 2, 28, 0, 1, 0, 0], [0, 0, 0, 0, 28, 2, 1, 0, 0], [0, 1, 2, 0, 27, 1, 0, 0, 0],
  [0, 0, 3, 2, 25, 0, 1, 0, 0], [1, 0, 0, 1, 28, 1, 0, 0, 0], [0, 1, 0, 0, 27, 2, 0, 1, 0], [0, 0, 1, 0, 24, 2, 4, 0, 0], [0, 0, 2, 0, 25, 3, 0, 1, 0], [0, 0, 0, 1, 26, 0, 3, 1, 0],
  [0, 0, 0, 3, 26, 1, 0, 0, 1], [0, 0, 0, 0, 27, 2, 1, 0, 1], [0, 1, 1, 3, 26, 0, 0, 0, 0], [0, 1, 0, 0, 25, 3, 2, 0, 0], [0, 0, 1, 0, 21, 6, 3, 0, 0], [0, 0, 2, 1, 27, 0, 0, 1, 0],
  [0, 0, 2, 2, 25, 0, 2, 0, 0], [0, 0, 2, 0, 23, 4, 2, 0, 0], [0, 0, 3, 1, 22, 5, 0, 0, 0], [0, 0, 3, 3, 24, 1, 0, 0, 0], [0, 0, 3, 0, 25, 2, 1, 0, 0], [0, 0, 0, 1, 24, 1, 5, 0, 0],
  [0, 0, 0, 2, 21, 4, 4, 0, 0], [0, 0, 0, 2, 26, 2, 0, 0, 1], [0, 0, 0, 3, 25, 0, 2, 1, 0], [0, 0, 0, 0, 26, 1, 3, 1, 0], [0, 1, 1, 0, 24, 5, 0, 0, 0], [0, 1, 0, 1, 27, 0, 2, 0, 0],
  [0, 1, 0, 5, 23, 2, 0, 0, 0], [0, 1, 0, 0, 22, 7, 1, 0, 0], [0, 0, 2, 4, 24, 0, 1, 0, 0], [0, 0, 2, 5, 21, 3, 0, 0, 0], [0, 0, 2, 0, 20, 8, 1, 0, 0], [0, 0, 2, 0, 27, 1, 0, 1, 0],
  [0, 0, 3, 2, 24, 2, 0, 0, 0], [0, 0, 0, 1, 21, 5, 4, 0, 0], [0, 0, 0, 1, 26, 3, 0, 0, 1], [0, 0, 0, 1, 27, 1, 0, 2, 0], [0, 0, 0, 3, 23, 1, 4, 0, 0], [0, 0, 0, 4, 20, 4, 3, 0, 0],
  [0, 0, 0, 5, 24, 0, 1, 1, 0], [0, 0, 0, 0, 23, 5, 2, 1, 0], [0, 1, 0, 2, 21, 7, 0, 0, 0], [0, 1, 0, 3, 26, 0, 1, 0, 0], [0, 1, 0, 4, 23, 3, 0, 0, 0], [0, 1, 0, 0, 27, 1, 2, 0, 0],
  [0, 0, 1, 2, 25, 0, 3, 0, 0], [0, 0, 1, 9, 20, 1, 0, 0, 0], [0, 0, 1, 0, 22, 7, 0, 1, 0], [0, 0, 1, 0, 23, 4, 3, 0, 0], [0, 0, 2, 2, 19, 8, 0, 0, 0], [0, 0, 2, 4, 21, 4, 0, 0, 0],
  [0, 0, 2, 0, 25, 2, 2, 0, 0], [0, 0, 3, 1, 24, 3, 0, 0, 0], [0, 0, 0, 1, 18, 9, 3, 0, 0], [0, 0, 0, 2, 23, 2, 4, 0, 0], [0, 0, 0, 3, 20, 5, 3, 0, 0], [0, 0, 0, 5, 21, 4, 0, 1, 0],
  [0, 0, 0, 5, 22, 1, 3, 0, 0], [0, 0, 0, 6, 19, 4, 2, 0, 0], [0, 0, 0, 0, 20, 9, 1, 1, 0], [0, 1, 1, 0, 26, 3, 0, 0, 0], [0, 1, 0, 1, 21, 8, 0, 0, 0], [0, 1, 0, 3, 23, 4, 0, 0, 0],
  [0, 1, 0, 0, 24, 5, 1, 0, 0], [0, 0, 1, 3, 26, 0, 0, 1, 0], [0, 0, 1, 4, 24, 0, 2, 0, 0], [0, 0, 1, 6, 18, 6, 0, 0, 0], [0, 0, 1, 8, 20, 2, 0, 0, 0], [0, 0, 1, 0, 20, 8, 2, 0, 0],
  [0, 0, 2, 1, 19, 9, 0, 0, 0], [0, 0, 2, 3, 21, 5, 0, 0, 0], [0, 0, 2, 5, 23, 1, 0, 0, 0], [0, 0, 2, 0, 22, 6, 1, 0, 0], [0, 0, 0, 1, 23, 3, 4, 0, 0], [0, 0, 0, 1, 28, 1, 0, 0, 1],
  [0, 0, 0, 2, 19, 9, 0, 1, 0], [0, 0, 0, 2, 20, 6, 3, 0, 0], [0, 0, 0, 3, 17, 9, 2, 0, 0], [0, 0, 0, 4, 21, 5, 0, 1, 0], [0, 0, 0, 4, 22, 2, 3, 0, 0], [0, 0, 0, 5, 19, 5, 2, 0, 0],
  [0, 0, 0, 6, 23, 1, 0, 1, 0], [0, 0, 0, 7, 21, 1, 2, 0, 0], [0, 0, 0, 8, 18, 4, 1, 0, 0], [0, 0, 0, 0, 25, 3, 2, 1, 0], [0, 1, 1, 1, 28, 0, 0, 0, 0], [0, 1, 0, 2, 23, 5, 0, 0, 0],
  [0, 1, 0, 4, 25, 1, 0, 0, 0], [0, 0, 1, 5, 18, 7, 0, 0, 0], [0, 0, 1, 6, 23, 0, 1, 0, 0], [0, 0, 1, 7, 20, 3, 0, 0, 0], [0, 0, 1, 0, 17, 12, 1, 0, 0], [0, 0, 1, 0, 24, 5, 0, 1, 0],
  [0, 0, 1, 0, 25, 2, 3, 0, 0], [0, 0, 2, 2, 21, 6, 0, 0, 0], [0, 0, 2, 4, 23, 2, 0, 0, 0], [0, 0, 3, 1, 26, 1, 0, 0, 0], [0, 0, 0, 1, 19, 10, 0, 1, 0], [0, 0, 0, 1, 20, 7, 3, 0, 0],
  [0, 0, 0, 1, 27, 0, 2, 1, 0], [0, 0, 0, 2, 17, 10, 2, 0, 0], [0, 0, 0, 3, 21, 6, 0, 1, 0], [0, 0, 0, 3, 22, 3, 3, 0, 0], [0, 0, 0, 4, 19, 6, 2, 0, 0], [0, 0, 0, 5, 23, 2, 0, 1, 0],
  [0, 0, 0, 6, 21, 2, 2, 0, 0], [0, 0, 0, 7, 18, 5, 1, 0, 0], [0, 0, 0, 9, 20, 1, 1, 0, 0], [0, 0, 0, 0, 22, 7, 1, 1, 0], [0, 1, 1, 0, 28, 1, 0, 0, 0], [0, 1, 0, 1, 23, 6, 0, 0, 0],
  [0, 1, 0, 3, 25, 2, 0, 0, 0], [0, 1, 0, 0, 26, 3, 1, 0, 0], [0, 0, 1, 4, 18, 8, 0, 0, 0], [0, 0, 1, 6, 20, 4, 0, 0, 0], [0, 0, 1, 0, 22, 6, 2, 0, 0], [0, 0, 2, 1, 21, 7, 0, 0, 0],
  [0, 0, 2, 2, 26, 0, 1, 0, 0], [0, 0, 2, 3, 23, 3, 0, 0, 0], [0, 0, 2, 0, 24, 4, 1, 0, 0], [0, 0, 0, 1, 25, 1, 4, 0, 0], [0, 0, 0, 2, 21, 7, 0, 1, 0], [0, 0, 0, 2, 22, 4, 3, 0, 0],
  [0, 0, 0, 3, 19, 7, 2, 0, 0], [0, 0, 0, 3, 26, 0, 1, 1, 0], [0, 0, 0, 4, 23, 3, 0, 1, 0], [0, 0, 0, 5, 21, 3, 2, 0, 0], [0, 0, 0, 6, 18, 6, 1, 0, 0], [0, 0, 0, 8, 20, 2, 1, 0, 0],
  [0, 0, 0, 0, 27, 1, 2, 1, 0], [0, 1, 0, 1, 28, 0, 1, 0, 0], [0, 1, 0, 2, 25, 3, 0, 0, 0], [0, 0, 1, 5, 20, 5, 0, 0, 0], [0, 0, 1, 7, 22, 1, 0, 0, 0], [0, 0, 1, 0, 19, 10, 1, 0, 0],
  [0, 0, 1, 0, 26, 3, 0, 1, 0], [0, 0, 2, 2, 23, 4, 0, 0, 0], [0, 0, 0, 1, 21, 8, 0, 1, 0], [0, 0, 0, 1, 22, 5, 3, 0, 0], [0, 0, 0, 2, 19, 8, 2, 0, 0], [0, 0, 0, 3, 23, 4, 0, 1, 0],
  [0, 0, 0, 3, 24, 1, 3, 0, 0], [0, 0, 0, 4, 21, 4, 2, 0, 0], [0, 0, 0, 7, 20, 3, 1, 0, 0], [0, 0, 0, 0, 24, 5, 1, 1, 0], [0, 1, 0, 1, 25, 4, 0, 0, 0], [0, 1, 0, 0, 28, 1, 1, 0, 0],
  [0, 0, 1, 1, 28, 0, 0, 1, 0], [0, 0, 1, 2, 26, 0, 2, 0, 0], [0, 0, 1, 4, 20, 6, 0, 0, 0], [0, 0, 1, 6, 22, 2, 0, 0, 0], [0, 0, 1, 0, 24, 4, 2, 0, 0], [0, 0, 2, 1, 23, 5, 0, 0, 0],
  [0, 0, 2, 3, 25, 1, 0, 0, 0], [0, 0, 2, 0, 26, 2, 1, 0, 0], [0, 0, 0, 2, 23, 5, 0, 1, 0], [0, 0, 0, 2, 24, 2, 3, 0, 0], [0, 0, 0, 3, 21, 5, 2, 0, 0], [0, 0, 0, 4, 25, 1, 0, 1, 0],
  [0, 0, 0, 5, 23, 1, 2, 0, 0], [0, 0, 0, 6, 20, 4, 1, 0, 0], [0, 1, 0, 2, 27, 1, 0, 0, 0], [0, 0, 1, 4, 25, 0, 1, 0, 0], [0, 0, 1, 5, 22, 3, 0, 0, 0], [0, 0, 1, 0, 21, 8, 1, 0, 0],
  [0, 0, 1, 0, 28, 1, 0, 1, 0], [0, 0, 2, 2, 25, 2, 0, 0, 0], [0, 0, 0, 1, 23, 6, 0, 1, 0], [0, 0, 0, 1, 24, 3, 3, 0, 0], [0, 0, 0, 2, 21, 6, 2, 0, 0], [0, 0, 0, 3, 25, 2, 0, 1, 0],
  [0, 0, 0, 4, 23, 2, 2, 0, 0], [0, 0, 0, 7, 22, 1, 1, 0, 0], [0, 0, 0, 0, 26, 3, 1, 1, 0], [0, 1, 0, 1, 27, 2, 0, 0, 0], [0, 0, 1, 4, 22, 4, 0, 0, 0], [0, 0, 1, 0, 26, 2, 2, 0, 0],
  [0, 0, 2, 1, 25, 3, 0, 0, 0], [0, 0, 0, 1, 28, 0, 1, 1, 0], [0, 0, 0, 2, 25, 3, 0, 1, 0], [0, 0, 0, 3, 23, 3, 2, 0, 0], [0, 0, 0, 6, 22, 2, 1, 0, 0], [0, 0, 1, 5, 24, 1, 0, 0, 0],
  [0, 0, 1, 0, 23, 6, 1, 0, 0], [0, 0, 0, 1, 25, 4, 0, 1, 0], [0, 0, 0, 1, 26, 1, 3, 0, 0], [0, 0, 0, 2, 23, 4, 2, 0, 0], [0, 0, 0, 0, 28, 1, 1, 1, 0], [0, 0, 1, 4, 24, 2, 0, 0, 0],
  [0, 0, 2, 1, 27, 1, 0, 0, 0], [0, 0, 0, 2, 27, 1, 0, 1, 0], [0, 0, 0, 3, 25, 1, 2, 0, 0], [0, 0, 1, 2, 27, 0, 1, 0, 0], [0, 0, 1, 0, 25, 4, 1, 0, 0], [0, 0, 0, 1, 27, 2, 0, 1, 0],
  [0, 0, 0, 2, 25, 2, 2, 0, 0], [0, 0, 1, 0, 27, 2, 1, 0, 0], [0, 0, 0, 1, 28, 1, 1, 0, 0], [0, 0, 1, 1, 24, 1, 4, 0, 0], [0, 0, 1, 0, 26, 1, 2, 1, 0], [0, 0, 0, 1, 27, 1, 1, 0, 1],
  [0, 1, 1, 1, 27, 0, 1, 0, 0], [0, 1, 0, 1, 25, 2, 2, 0, 0], [0, 0, 1, 3, 23, 1, 3, 0, 0], [0, 0, 2, 1, 23, 3, 2, 0, 0], [0, 0, 3, 1, 25, 1, 1, 0, 0], [0, 1, 1, 1, 24, 4, 0, 0, 0],
  [0, 1, 1, 0, 27, 1, 1, 0, 0], [0, 1, 0, 3, 24, 2, 1, 0, 0], [0, 0, 1, 2, 23, 2, 3, 0, 0], [0, 0, 1, 4, 24, 1, 0, 1, 0], [0, 0, 1, 5, 22, 1, 2, 0, 0], [0, 0, 2, 3, 22, 3, 1, 0, 0],
  [0, 0, 0, 1, 23, 4, 2, 1, 0], [0, 1, 1, 2, 26, 1, 0, 0, 0], [0, 1, 0, 2, 24, 3, 1, 0, 0], [0, 0, 1, 1, 22, 6, 0, 1, 0], [0, 0, 1, 1, 23, 3, 3, 0, 0], [0, 0, 1, 2, 20, 6, 2, 0, 0],
  [0, 0, 1, 3, 24, 2, 0, 1, 0], [0, 0, 1, 4, 22, 2, 2, 0, 0], [0, 0, 1, 7, 21, 1, 1, 0, 0], [0, 0, 1, 0, 25, 3, 1, 1, 0], [0, 0, 2, 1, 25, 1, 2, 0, 0], [0, 0, 2, 2, 22, 4, 1, 0, 0],
  [0, 0, 0, 2, 25, 1, 2, 1, 0], [0, 0, 0, 3, 22, 4, 1, 1, 0], [0, 1, 1, 1, 26, 2, 0, 0, 0], [0, 1, 0, 1, 24, 4, 1, 0, 0], [0, 0, 1, 1, 20, 7, 2, 0, 0], [0, 0, 1, 1, 27, 0, 1, 1, 0],
  [0, 0, 1, 2, 24, 3, 0, 1, 0], [0, 0, 1, 3, 22, 3, 2, 0, 0], [0, 0, 1, 4, 19, 6, 1, 0, 0], [0, 0, 1, 6, 21, 2, 1, 0, 0], [0, 0, 2, 1, 22, 5, 1, 0, 0], [0, 0, 2, 3, 24, 1, 1, 0, 0],
  [0, 0, 0, 1, 25, 2, 2, 1, 0], [0, 0, 0, 2, 22, 5, 1, 1, 0], [0, 0, 0, 4, 24, 1, 1, 1, 0], [0, 1, 0, 2, 26, 1, 1, 0, 0], [0, 0, 1, 1, 17, 11, 1, 0, 0], [0, 0, 1, 1, 24, 4, 0, 1, 0],
  [0, 0, 1, 1, 25, 1, 3, 0, 0], [0, 0, 1, 2, 22, 4, 2, 0, 0], [0, 0, 1, 3, 19, 7, 1, 0, 0], [0, 0, 1, 5, 21, 3, 1, 0, 0], [0, 0, 1, 0, 27, 1, 1, 1, 0], [0, 0, 2, 2, 24, 2, 1, 0, 0],
  [0, 0, 0, 1, 22, 6, 1, 1, 0], [0, 0, 0, 3, 24, 2, 1, 1, 0], [0, 1, 0, 1, 26, 2, 1, 0, 0], [0, 0, 1, 1, 22, 5, 2, 0, 0], [0, 0, 1, 2, 19, 8, 1, 0, 0], [0, 0, 1, 2, 26, 1, 0, 1, 0],
  [0, 0, 1, 3, 24, 1, 2, 0, 0], [0, 0, 1, 4, 21, 4, 1, 0, 0], [0, 0, 2, 1, 24, 3, 1, 0, 0], [0, 0, 0, 2, 24, 3, 1, 1, 0], [0, 0, 1, 1, 19, 9, 1, 0, 0], [0, 0, 1, 1, 26, 2, 0, 1, 0],
  [0, 0, 1, 2, 24, 2, 2, 0, 0], [0, 0, 1, 3, 21, 5, 1, 0, 0], [0, 0, 1, 5, 23, 1, 1, 0, 0], [0, 0, 0, 1, 24, 4, 1, 1, 0], [0, 0, 1, 1, 24, 3, 2, 0, 0], [0, 0, 1, 2, 21, 6, 1, 0, 0],
  [0, 0, 1, 4, 23, 2, 1, 0, 0], [0, 0, 2, 1, 26, 1, 1, 0, 0], [0, 0, 0, 2, 26, 1, 1, 1, 0], [0, 0, 1, 1, 21, 7, 1, 0, 0], [0, 0, 1, 3, 23, 3, 1, 0, 0], [0, 0, 0, 1, 26, 2, 1, 1, 0],
  [0, 0, 1, 1, 26, 1, 2, 0, 0], [0, 0, 1, 2, 23, 4, 1, 0, 0], [0, 0, 1, 1, 23, 5, 1, 0, 0], [0, 0, 1, 3, 25, 1, 1, 0, 0], [0, 0, 1, 2, 25, 2, 1, 0, 0], [0, 0, 1, 1, 25, 3, 1, 0, 0],
  [0, 0, 1, 1, 27, 1, 1, 0, 0], [0, 0, 1, 2, 25, 1, 1, 1, 0], [0, 0, 1, 1, 25, 2, 1, 1, 0]]

theorem plain_all : plainList.all plainCheck = true := by decide +kernel

/-- None of the histograms of `plainList` occurs. -/
theorem plain_ok : ∀ hv ∈ plainList, NoHist vals hv :=
  fun hv h => plain_sound hv (List.all_eq_true.mp plain_all hv h)

end LeapsInBounds.Proofs.BookRamsey51031
