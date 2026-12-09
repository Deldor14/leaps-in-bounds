module

public import LeapsInBounds.Statements.LineArrangement
import LeapsInBounds.Proofs.AffineLineTriangle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LeapsInBounds.Proofs.AffineLineFour

open Finset

/-- Signed weights with zero mass can have strictly positive first moment exactly
when some positive weight lies above a negative weight. The normalization sets
the first moment to one. -/
public theorem signed_moment_iff {n : ℕ} (t : Fin n → ℝ) (s : Fin n → SignType) :
    (∃ z : Fin n → ℝ, (∀ i, SignType.sign (z i) = s i) ∧ (∑ i, z i) = 0 ∧
      ∑ i, t i * z i = 1) ↔ ∃ i j, s i = -1 ∧ s j = 1 ∧ t i < t j := by
  classical
  constructor
  · rintro ⟨z, hs, hsum, ht⟩
    have hn : ∃ i, z i < 0 := by
      by_contra! h
      have hz (i) : z i = 0 := by
        have hi := single_le_sum (f := z) (fun j _ => h j) (mem_univ i)
        exact le_antisymm (hsum ▸ hi) (h i)
      simp [hz] at ht
    let neg := univ.filter (fun i => z i < 0)
    obtain ⟨i₀, hi₀⟩ := hn
    have hne : neg.Nonempty := ⟨i₀, by simp [neg, hi₀]⟩
    obtain ⟨i, hi, hmin⟩ := exists_min_image neg t hne
    have hzi : z i < 0 := (mem_filter.mp hi).2
    by_contra hbad
    have nonpos (j) : (t j - t i) * z j ≤ 0 := by
      rcases lt_trichotomy (z j) 0 with hj | hj | hj
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin _ (by simp [neg, hj]))) hj.le
      · simp [hj]
      · have hle : t j ≤ t i := le_of_not_gt fun hlt =>
          hbad ⟨i,j,(hs i).symm.trans (sign_neg hzi),(hs j).symm.trans (sign_pos hj),hlt⟩
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hj.le
    have H := sum_nonpos (s := (univ : Finset (Fin n))) (fun j _ => nonpos j)
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsum, ht, mul_zero, sub_zero] at H
    norm_num at H
  · rintro ⟨i,j,hi,hj,hij⟩
    have hne : i ≠ j := fun h => (h ▸ hij).false
    let b (k : Fin n) : ℝ := s k
    let S := ∑ k, b k
    let T := ∑ k, t k * b k
    let M := max 0 (max (-S) ((t i*S - T)/(t j-t i))) + 1
    have step {x y : ℝ} (h : x ≤ y) : x < y+1 := by linarith
    have hM : 0 < M := step (le_max_left ..)
    have hMS : -S < M := step (le_trans (le_max_left ..) (le_max_right ..))
    have hMT : (t i*S - T)/(t j-t i) < M :=
      step (le_trans (le_max_right ..) (le_max_right ..))
    let z (k : Fin n) := b k + (if j = k then M else 0) - (if i = k then M+S else 0)
    have mass : (∑ k, z k) = 0 := by simp [z, sum_sub_distrib, sum_add_distrib, S]; ring
    have moment : 0 < ∑ k, t k * z k := by
      simp only [z, mul_sub, mul_add, mul_ite, mul_zero, sum_sub_distrib, sum_add_distrib,
        sum_ite_eq, mem_univ, ite_true]
      have h := (div_lt_iff₀ (sub_pos.mpr hij)).mp hMT
      change 0 < T + t j*M - (t i*M + t i*S)
      linarith
    have signs (k) : SignType.sign (z k) = s k := by
      by_cases hki : i = k
      · subst k
        rw [hi]
        apply sign_neg
        simp [z, b, hi, hne.symm]
        linarith
      by_cases hkj : j = k
      · subst k
        rw [hj]
        apply sign_pos
        simp [z, b, hj, hne]
        linarith
      simp [z, b, hki, hkj]
      cases s k <;> simp
    let D := ∑ k, t k * z k
    have hD : 0 < D := moment
    refine ⟨fun k => D⁻¹ * z k, fun k => ?_, ?_, ?_⟩
    · rw [sign_mul, sign_pos (inv_pos.mpr hD), one_mul, signs]
    · rw [← mul_sum, mass, mul_zero]
    · simp_rw [mul_left_comm (t _) D⁻¹]
      rw [← mul_sum, inv_mul_cancel₀ hD.ne']

open LineArrangement AffineLineTriangle

private def firstThree (A : Arrangement 4) : Arrangement 3 where
  line i := A.line i.castSucc
  distinct i j h := A.distinct _ _ (by intro eq; exact h (Fin.castSucc_injective _ eq))

private theorem general_three (A : Arrangement 4) (h : A.IsGeneral) : (firstThree A).IsGeneral := by
  constructor
  · intro i j hij
    exact h.1 _ _ (Fin.castSucc_injective 3 |>.ne hij)
  · intro i j k hij hjk hik
    exact h.2 _ _ _ ((Fin.castSucc_injective 3).ne hij)
      ((Fin.castSucc_injective 3).ne hjk) ((Fin.castSucc_injective 3).ne hik)

private theorem side_zero (l : Line) (p : ℝ × ℝ) : l.side p = 0 ↔ valAt l p = 0 :=
  sign_eq_zero_iff

private theorem fourth_values (A : Arrangement 4) (h : A.IsGeneral)
    (F : Frame (firstThree A)) :
    let c := fun i => valAt (A.line 3) (F.vertex i)
    (∀ i, c i ≠ 0) ∧ Function.Injective c := by
  let c (i : Fin 3) := valAt (A.line 3) (F.vertex i)
  change (∀ i, c i ≠ 0) ∧ Function.Injective c
  have nz_aux (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : c i ≠ 0 := by
    intro hi
    exact h.2 j.castSucc k.castSucc 3 ((Fin.castSucc_injective 3).ne hjk)
      (Fin.castSucc_ne_last k) (Fin.castSucc_ne_last j) ⟨F.vertex i, (side_zero _ _).mpr (F.off i j hij),
        (side_zero _ _).mpr (F.off i k hik), (side_zero _ _).mpr hi⟩
  have nz (i) : c i ≠ 0 := by
    fin_cases i
    · exact nz_aux 0 1 2 (by decide) (by decide) (by decide)
    · exact nz_aux 1 0 2 (by decide) (by decide) (by decide)
    · exact nz_aux 2 0 1 (by decide) (by decide) (by decide)
  refine ⟨nz, ?_⟩
  intro i j heq
  by_contra hij
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;>
      first | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩
  obtain ⟨p, hk, hlast⟩ := h.1 k.castSucc 3 (Fin.castSucc_ne_last k)
  have he := F.line_eq p k
  have hw : F.weight p k = 0 := by
    rw [show valAt ((firstThree A).line k) p = 0 from (side_zero _ _).mp hk] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (F.diagonal_ne k)
  have hsum := F.interpolate (A.line 3) p
  have H : (∑ l, F.weight p l * c l) = c i := calc
    _ = ∑ l, F.weight p l * c i := by
      apply sum_congr rfl
      intro l _
      by_cases hl : l = k
      · simp [hl, hw]
      · have cases₃ : l = i ∨ l = j := by omega
        rcases cases₃ with rfl | rfl <;> simp [heq]
    _ = _ := by rw [← sum_mul, F.total, one_mul]
  exact nz i (H.symm.trans (hsum.symm.trans ((side_zero _ _).mp hlast)))

private abbrev Signs := Fin 4 → SignType

private def patterns (t : Fin 4 → ℝ) : Set Signs :=
  {s | ∃ i j, s i = -1 ∧ s j = 1 ∧ t i < t j}

private theorem normalized (A : Arrangement 4) (h : A.IsGeneral) :
    ∃ t : Fin 4 → ℝ, Function.Injective t ∧ ∃ e : Signs, (∀ i, e i ≠ 0) ∧
      A.covectors = (fun s i => e i * s i) '' patterns t := by
  obtain ⟨F⟩ := exists_frame (firstThree A) (general_three A h)
  let c (i : Fin 3) := valAt (A.line 3) (F.vertex i)
  obtain ⟨hc, hinj⟩ := fourth_values A h F
  change ∀ i, c i ≠ 0 at hc
  change Function.Injective c at hinj
  let t : Fin 4 → ℝ := Fin.snoc (fun i => (c i)⁻¹) 0
  let q : Fin 4 → ℝ := Fin.snoc (fun i => valAt ((firstThree A).line i) (F.vertex i) / c i) (-1)
  let Z (p : ℝ × ℝ) : Fin 4 → ℝ :=
    Fin.snoc (fun i => c i * F.weight p i) (-(∑ i, c i * F.weight p i))
  have ht : Function.Injective t := by
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp
    · rename_i j
      intro he
      have hzero : (c j)⁻¹ = 0 := by simpa only [t, Fin.snoc_last, Fin.snoc_castSucc] using he.symm
      exact ((inv_ne_zero (hc j)) hzero).elim
    · simp only [t, Fin.snoc_last, Fin.snoc_castSucc]; simp [hc]
    · simp [t, hinj.eq_iff]
  have hq (i) : q i ≠ 0 := by
    induction i using Fin.lastCases with
    | last => simp only [q, Fin.snoc_last]; norm_num
    | cast i => simpa [q] using div_ne_zero (F.diagonal_ne i) (hc i)
  have mass (p) : (∑ i, Z p i) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Z, Fin.snoc_last, Fin.snoc_castSucc, add_neg_cancel]
  have moment (p) : (∑ i, t i * Z p i) = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [t, Z, Fin.snoc_last, Fin.snoc_castSucc, zero_mul, add_zero]
    simpa [← mul_assoc, hc] using F.total p
  have side (p) (i) : (A.line i).side p = SignType.sign (q i) * SignType.sign (Z p i) := by
    change SignType.sign (valAt _ _) = _
    rw [← sign_mul]
    congr 1
    induction i using Fin.lastCases with
    | last =>
      simp only [q, Z, Fin.snoc_last]
      simpa [q, Z, c, mul_comm] using F.interpolate (A.line 3) p
    | cast i =>
      simpa [q, Z, firstThree, ← mul_assoc, hc] using F.line_eq p i
  have realize (z : Fin 4 → ℝ) (hz : (∑ i, z i) = 0) (hm : (∑ i, t i*z i) = 1) :
      ∃ p, Z p = z := by
    let w (i : Fin 3) := (c i)⁻¹ * z i.castSucc
    have hw : ∑ i, w i = 1 := by
      rw [Fin.sum_univ_castSucc] at hm
      simpa only [t, w, Fin.snoc_last, Fin.snoc_castSucc, zero_mul, add_zero] using hm
    obtain ⟨p, hp⟩ := F.realize w hw
    have first (i : Fin 3) : c i * F.weight p i = z i.castSucc := by
      rw [hp]
      simp [w, hc]
    refine ⟨p, funext fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.sum_univ_castSucc] at hz
      simp only [Z, Fin.snoc_last, first]
      linarith
    | cast i => simpa [Z] using first i
  refine ⟨t, ht, fun i => SignType.sign (q i), fun i => sign_ne_zero.mpr (hq i), ?_⟩
  ext s
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, (signed_moment_iff _ _).mp ⟨Z p, fun _ => rfl, mass p, moment p⟩,
      funext fun i => (side p i).symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨z, hsign, hz, hm⟩ := (signed_moment_iff t s).mpr hs
    obtain ⟨p, hp⟩ := realize z hz hm
    exact ⟨p, funext fun i => by simpa only [hp, hsign] using side p i⟩

private theorem cancel (a b s : SignType) (ha : a ≠ 0) : (b*a)*(a*s) = b*s := by
  cases a <;> cases b <;> cases s <;> first | rfl | exact (ha rfl).elim

/-- In general position the sorted order of four distinct thresholds gives the same
normal form for the covectors of every arrangement. -/
public theorem equivalent (A B : Arrangement 4) (hA : A.IsGeneral) (hB : B.IsGeneral) :
    Equivalent A B := by
  obtain ⟨ta, ia, a, ha, eA⟩ := normalized A hA
  obtain ⟨tb, ib, b, hb, eB⟩ := normalized B hB
  let α := Tuple.sort ta
  let β := Tuple.sort tb
  let σ := β.symm.trans α
  have monoA : StrictMono (ta ∘ α) :=
    (Tuple.monotone_sort ta).strictMono_of_injective (ia.comp α.injective)
  have monoB : StrictMono (tb ∘ β) :=
    (Tuple.monotone_sort tb).strictMono_of_injective (ib.comp β.injective)
  have lt_iff (i j) : ta (σ i) < ta (σ j) ↔ tb i < tb j := by
    change (ta ∘ α) (β.symm i) < (ta ∘ α) (β.symm j) ↔ _
    rw [monoA.lt_iff_lt, ← monoB.lt_iff_lt]
    simp
  refine ⟨σ, fun i => b i * a (σ i), fun i => mul_ne_zero (hb i) (ha _), ?_⟩
  rw [eA, eB]
  ext z
  constructor
  · rintro ⟨s, ⟨i,j,hi,hj,hlt⟩, rfl⟩
    let u : Signs := fun k => s (σ.symm k)
    have hu : u ∈ patterns ta := ⟨σ i, σ j, by simpa [u] using hi,
      by simpa [u] using hj, (lt_iff _ _).mpr hlt⟩
    refine ⟨_, ⟨u, hu, rfl⟩, funext fun k => ?_⟩
    simpa [u] using cancel (a (σ k)) (b k) (s k) (ha _)
  · rintro ⟨_, ⟨u, ⟨i,j,hi,hj,hlt⟩, rfl⟩, rfl⟩
    let s : Signs := fun k => u (σ k)
    have hs : s ∈ patterns tb := ⟨σ.symm i, σ.symm j, by simpa [s] using hi,
      by simpa [s] using hj, (lt_iff _ _).mp (by simpa using hlt)⟩
    exact ⟨s, hs, funext fun k => (cancel (a (σ k)) (b k) (s k) (ha _)).symm⟩

public theorem upper : GeneralUpperBound 4 1 := by
  intro A h
  exact ⟨0, 1, by decide, equivalent (A 0) (A 1) (h 0) (h 1)⟩

end LeapsInBounds.Proofs.AffineLineFour
