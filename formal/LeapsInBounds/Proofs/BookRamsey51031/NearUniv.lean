module

public import LeapsInBounds.Proofs.BookRamsey51031.NearTight

/-!
# R(B_5, B_10) <= 31: universal vertices

A vertex is *universal* if it is adjacent to every tight vertex. Two distinct universal vertices have at least
`t` common neighbours, where `t` is the number of tight vertices (`univ_pair`). For a vertex `p` of degree `14`,
identity (C) shows that exactly half of its row deficit lies on the neighbours of each tight vertex. Hence, if
at least half of the row deficit of `p` lies on vertices with no tight neighbour, then every other deficiency
neighbour of `p` is universal (`half_univ`). A vertex of degree `13` with row deficit `1` has no tight neighbour
and its unique deficiency neighbour is universal (`leaf_univ`).

These tools are used in `NearSmall.lean`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

/-- `p` is adjacent to every tight vertex. -/
def Univ (p : Fin Cell.N) : Prop := ∀ z, Tight G 14 z → ar G z p = 1

/-- The number of common neighbours of two distinct vertices. -/
theorem cRR_eq {u v : Fin Cell.N} (ne : u ≠ v) :
    cRR G u v = 8 + dl G 14 u + dl G 14 v - tdef G u v - (4 + dl G 14 u + dl G 14 v) * ar G u v := by
  have h1 := Mz_mul_apply G 14 2 u v
  have h2 := Mz_sq G 14 2 4 hc5 hh5 u v
  simp only [ne, ite_false, wz] at h1 h2
  linarith

theorem tight_count : (#(tightSet G) : ℤ) = ∑ u, (if Tight G 14 u then (1 : ℤ) else 0) := by
  rw [tightSet, card_filter]
  push_cast
  rfl

/-- Two distinct universal vertices have at least `t` common neighbours. -/
theorem univ_pair {p q : Fin Cell.N} (ne : p ≠ q) (hp : Univ G p) (hq : Univ G q) :
    (#(tightSet G) : ℤ) + tdef G p q + (4 + dl G 14 p + dl G 14 q) * ar G p q ≤ 8 + dl G 14 p + dl G 14 q := by
  have h := cRR_eq G ne
  have : (#(tightSet G) : ℤ) ≤ cRR G p q := by
    rw [tight_count, cRR]
    apply sum_le_sum
    intro w _
    by_cases hw : Tight G 14 w
    · rw [ar_symm G p w, ar_symm G q w, hp w hw, hq w hw]
      simp [hw]
    · simp only [hw, ite_false]
      exact mul_nonneg (ar_nonneg' G p w) (ar_nonneg' G q w)
  linarith

/-- A universal vertex is not tight. -/
theorem Univ.not_tight {p : Fin Cell.N} (hp : Univ G p) : ¬ Tight G 14 p := by
  intro h
  have := hp p h
  rw [ar_self] at this
  norm_num at this

/-- A sum of non-negative integers equal to `1` has exactly one non-zero term. -/
theorem unique_of_sum_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (nn : ∀ i ∈ s, 0 ≤ f i)
    (h : ∑ i ∈ s, f i = 1) : ∃ p ∈ s, f p = 1 ∧ ∀ i ∈ s, i ≠ p → f i = 0 := by
  obtain ⟨p, hp, pos⟩ := exists_pos_of_sum_pos s f (by rw [h]; norm_num)
  have e := add_sum_erase s f hp
  have nn' : ∀ i ∈ s.erase p, 0 ≤ f i := fun i hi => nn i (mem_of_mem_erase hi)
  have r0 := sum_nonneg nn'
  have z : ∑ i ∈ s.erase p, f i = 0 := by omega
  refine ⟨p, hp, by omega, ?_⟩
  intro i hi ne
  exact (sum_eq_zero_iff_of_nonneg nn').mp z i (mem_erase.mpr ⟨ne, hi⟩)

/-- A symmetric double sum with zero diagonal is even. -/
theorem even_sum_symm {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ι → ℤ) (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, f i i = 0) : Even (∑ i ∈ s, ∑ j ∈ s, f i j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [sum_insert ha, hd, zero_add, sum_add_distrib]
    have e : ∑ i ∈ s, f i a = ∑ j ∈ s, f a j := sum_congr rfl (fun i _ => hs i a)
    rw [e]
    obtain ⟨k, hk⟩ := ih
    exact ⟨∑ j ∈ s, f a j + k, by rw [hk]; ring⟩

/-- A class that contains a vertex is not empty. -/
theorem clsN_pos {u : Fin Cell.N} {d : ℤ} (h : dl G 14 u = d) : 1 ≤ clsN G d := by
  have := single_le_sum (f := fun x => if dl G 14 x = d then (1 : ℤ) else 0)
    (fun x _ => by split_ifs <;> norm_num) (mem_univ u)
  simp only [h, ite_true] at this
  exact this

/-- A vertex has no neighbours in an empty class. -/
theorem nbC_zero {d : ℤ} (h : clsN G d = 0) (u : Fin Cell.N) : nbC G u d = 0 := by
  have h1 := nbC_le G u d
  have h2 := nbC_nonneg G u d
  rw [h] at h1
  split_ifs at h1 <;> linarith

/-- Common neighbours of a vertex `y` with no tight neighbour and a universal vertex `w`, both of degree `13`
and with pair deficit `1`, when all degrees are `13` or `14`. -/
theorem leaf_bound (hw2 : ∀ u, dl G 14 u = -1 ∨ dl G 14 u = 0) {y w : Fin Cell.N} (hy : dl G 14 y = -1)
    (hw : dl G 14 w = -1) (hd : tdef G y w = 1) (hu : Univ G w) (hiso : ∀ z, Tight G 14 z → ar G z y = 0) :
    5 - ar G y w + (#(tightSet G) : ℤ) ≤ nbC G y (-1) + nbC G w 0 := by
  have ne : y ≠ w := by
    intro h
    rw [h] at hd
    simp [tdef, ar_self, ab_self] at hd
  have c := cRR_eq G ne
  rw [hy, hw, hd] at c
  have term : ∀ v, ar G y v * ar G w v ≤
      (ar G y v * (if dl G 14 v = -1 then 1 else 0) - (if v = w then ar G y w else 0)) +
      (ar G w v * (if dl G 14 v = 0 then 1 else 0) - (if Tight G 14 v then 1 else 0)) := by
    intro v
    have h1 := ar_nonneg' G y v
    have h2 := ar_le_one G y v
    have h3 := ar_nonneg' G w v
    have h4 := ar_le_one G w v
    by_cases tv : Tight G 14 v
    · have dv : dl G 14 v = 0 := by simp [dl, tv.1]
      have e1 : ar G y v = 0 := by rw [ar_symm]; exact hiso v tv
      have e2 : ar G w v = 1 := by rw [ar_symm]; exact hu v tv
      have nvw : v ≠ w := by
        intro h
        rw [h, hw] at dv
        norm_num at dv
      simp [tv, dv, e1, e2, nvw]
    · rcases hw2 v with dv | dv
      · by_cases vw : v = w
        · subst vw
          simp [tv, dv, ar_self]
        · simp only [tv, dv, vw, ite_true, ite_false, mul_one]
          norm_num
          nlinarith
      · have nvw : v ≠ w := by
          intro h
          rw [h, hw] at dv
          norm_num at dv
        simp only [tv, dv, nvw, ite_true, ite_false, mul_one]
        norm_num
        nlinarith
  have s := sum_le_sum (fun v (_ : v ∈ univ) => term v)
  have e1 : ∑ v, (if v = w then ar G y w else 0) = ar G y w := by simp
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, e1, ← tight_count] at s
  unfold cRR at c
  unfold nbC
  linarith

variable (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
include red blue

/-- If at least half of the row deficit of a vertex `p` of degree `14` lies on vertices with no tight neighbour,
then `p` has another deficiency neighbour, and it is universal. -/
theorem half_univ {p : Fin Cell.N} (hp : dl G 14 p = 0) (ι : Fin Cell.N → ℤ) (h01 : ∀ u, ι u = 0 ∨ ι u = 1)
    (hiso : ∀ u, ι u = 1 → ∀ z, Tight G 14 z → ar G z u = 0) (hex : ∃ z, Tight G 14 z)
    (hpos : 0 < rhoAct G p) (hbig : rhoAct G p ≤ 2 * ∑ u, ι u * tdef G p u) :
    ∃ q, 0 < tdef G p q ∧ ι q = 0 ∧ Univ G q := by
  have nn : ∀ u, 0 ≤ tdef G p u := fun u => tdef_nonneg G red blue p u
  have key : ∀ z, Tight G 14 z → ∀ u, (1 - ι u - ar G z u) * tdef G p u = 0 := by
    intro z hz
    have c := C5 G red blue hz p
    rw [hp] at c
    have c' : 2 * ∑ u, ar G z u * tdef G p u = rhoAct G p := by
      have : ∑ u, ar G z u * tdef G p u = ∑ u, ar G z u * tdef G u p :=
        sum_congr rfl (fun u _ => by rw [tdef_symm' G p u])
      rw [this]
      linarith
    have tnn : ∀ u ∈ (univ : Finset (Fin Cell.N)), 0 ≤ (1 - ι u - ar G z u) * tdef G p u := by
      intro u _
      apply mul_nonneg _ (nn u)
      rcases h01 u with h | h
      · have := ar_le_one G z u
        rw [h]; linarith
      · rw [h, hiso u h z hz]; norm_num
    have tot : ∑ u, (1 - ι u - ar G z u) * tdef G p u =
        rhoAct G p - ∑ u, ι u * tdef G p u - ∑ u, ar G z u * tdef G p u := by
      rw [rhoAct, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl; intro u _; ring
    have s0 := sum_nonneg tnn
    have z0 : ∑ u, (1 - ι u - ar G z u) * tdef G p u = 0 := by linarith
    intro u
    exact (sum_eq_zero_iff_of_nonneg tnn).mp z0 u (mem_univ u)
  obtain ⟨z0, hz0⟩ := hex
  have pos : 0 < ∑ u, (1 - ι u) * tdef G p u := by
    have e : ∑ u, (1 - ι u) * tdef G p u = ∑ u, ar G z0 u * tdef G p u := by
      rw [← sub_eq_zero, ← sum_sub_distrib]
      apply sum_eq_zero
      intro u _
      have := key z0 hz0 u
      linarith
    have c := C5 G red blue hz0 p
    rw [hp] at c
    have : ∑ u, ar G z0 u * tdef G p u = ∑ u, ar G z0 u * tdef G u p :=
      sum_congr rfl (fun u _ => by rw [tdef_symm' G p u])
    rw [e, this]
    linarith
  obtain ⟨q, -, hq⟩ := exists_pos_of_sum_pos _ _ pos
  have iq : ι q = 0 := by
    rcases h01 q with h | h
    · exact h
    · rw [h] at hq; norm_num at hq
  have tq : 0 < tdef G p q := by
    rw [iq] at hq; linarith
  refine ⟨q, tq, iq, ?_⟩
  intro z hz
  have := key z hz q
  rw [iq] at this
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

/-- A vertex of degree `13` with row deficit `1` has no tight neighbour, and its unique deficiency neighbour is
universal. -/
theorem leaf_univ {x : Fin Cell.N} (hx : dl G 14 x = -1) (hr : rhoAct G x = 1) :
    ∃ p, tdef G x p = 1 ∧ (∀ u, u ≠ p → tdef G x u = 0) ∧ Univ G p ∧ ∀ z, Tight G 14 z → ar G z x = 0 := by
  obtain ⟨p, -, hp1, hp0⟩ := unique_of_sum_one univ (fun u => tdef G x u)
    (fun u _ => tdef_nonneg G red blue x u) hr
  have both : ∀ z, Tight G 14 z → ar G z p = 1 ∧ ar G z x = 0 := by
    intro z hz
    have c := C5 G red blue hz x
    rw [hx, hr] at c
    have e : ∑ u, ar G z u * tdef G u x = ar G z p := by
      rw [sum_eq_single p]
      · rw [tdef_symm' G p x, hp1, mul_one]
      · intro u _ hu
        rw [tdef_symm' G u x, hp0 u (mem_univ u) hu, mul_zero]
      · intro h; exact absurd (mem_univ p) h
    rw [e] at c
    rcases ar_zero_or_one G z p with a | a <;> rcases ar_zero_or_one G z x with b | b <;>
      rw [a, b] at c <;> norm_num at c
    exact ⟨a, b⟩
  exact ⟨p, hp1, fun u hu => hp0 u (mem_univ u) hu, fun z hz => (both z hz).1, fun z hz => (both z hz).2⟩

end LeapsInBounds.Proofs.BookRamsey51031
