module

public import LeapsInBounds.Proofs.AffineLineFour
import Mathlib.Tactic

/-! # Signs of vectors whose mass and first moment vanish

The positive and negative supports must balance at a common real
barycenter. This includes the case where all supported sites coincide.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.AffineLineFourAll

open Finset

def Up {n : ℕ} (t : Fin n → ℝ) (s : Fin n → SignType) : Prop :=
  ∃ i j, s i = -1 ∧ s j = 1 ∧ t i < t j

def Balanced {n : ℕ} (t : Fin n → ℝ) (s : Fin n → SignType) : Prop :=
  (∀ i, s i = 0) ∨ (∃ i j, s i = -1 ∧ s j = 1 ∧
    ((∀ k l, s k ≠ 0 → s l ≠ 0 → t k = t l) ∨ (Up t s ∧ Up (-t) s)))

private theorem negative_of_mass {n : ℕ} (z : Fin n → ℝ) (hs : ∑ i,z i = 0)
    (hz : ∃ i,z i ≠ 0) : ∃ i,z i < 0 := by
  by_contra! h
  obtain ⟨i,hi⟩ := hz
  exact hi ((sum_eq_zero_iff_of_nonneg fun j _ => h j).mp hs i (mem_univ i))

private theorem constant_of_no_up {n} (z t : Fin n → ℝ) (s : Fin n → SignType)
    (hs : ∀ i, SignType.sign (z i) = s i) (hm : ∑ i,z i = 0)
    (ht : ∑ i,t i*z i = 0) (hn : ∃ i,z i < 0) (hu : ¬Up t s) :
    ∀ k l, s k ≠ 0 → s l ≠ 0 → t k = t l := by
  classical
  let neg := univ.filter fun i => z i < 0
  obtain ⟨i,hi⟩ := hn
  obtain ⟨b,hb,hmin⟩ := exists_min_image neg t ⟨i,by simp [neg,hi]⟩
  have bn := (mem_filter.mp hb).2
  have nonpos (j) : (t j-t b)*z j ≤ 0 := by
    rcases lt_trichotomy (z j) 0 with hj|hj|hj
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin _ (by simp [neg,hj]))) hj.le
    · simp [hj]
    · have hle : t j ≤ t b := le_of_not_gt (fun hl =>
        hu ⟨b,j,(hs b).symm.trans (sign_neg bn),(hs j).symm.trans (sign_pos hj),hl⟩)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hj.le
  have he : ∑ j,(t j-t b)*z j = 0 := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,hm,ht,mul_zero,sub_zero]
  have equal (j) (hj : s j ≠ 0) : t j = t b := by
    have hh := (sum_eq_zero_iff_of_nonpos fun k _ => nonpos k).mp he j (mem_univ j)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (fun h => hj (by rw [← hs j,h]; simp)))
  exact fun k l hk hl => (equal k hk).trans (equal l hl).symm

theorem balanced_iff {n} (t : Fin n → ℝ) (s : Fin n → SignType) :
    (∃ z : Fin n → ℝ, (∀ i, SignType.sign (z i) = s i) ∧ (∑ i,z i)=0 ∧
      (∑ i,t i*z i)=0) ↔ Balanced t s := by
  classical
  constructor
  · rintro ⟨z,hs,hm,ht⟩
    by_cases zero : ∀ i,s i=0
    · exact Or.inl zero
    have nz : ∃ i,z i ≠ 0 := by
      by_contra! all
      exact zero (fun i => by rw [← hs i,all]; simp)
    obtain ⟨i,hi⟩ := negative_of_mass z hm nz
    have negz : ∑ i,(-z) i = 0 := by simpa using congrArg Neg.neg hm
    obtain ⟨j,hj⟩ := negative_of_mass (-z) negz (by simpa using nz)
    have hj' : 0 < z j := by simpa using hj
    refine Or.inr ⟨i,j,(hs i).symm.trans (sign_neg hi),(hs j).symm.trans (sign_pos hj'),?_⟩
    by_cases hu : Up t s
    · by_cases hv : Up (-t) s
      · exact Or.inr ⟨hu,hv⟩
      · have ht' : ∑ i,(-t) i*z i = 0 := by simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,ht,neg_zero]
        have hh := constant_of_no_up z (-t) s hs hm ht' ⟨i,hi⟩ hv
        exact Or.inl (fun k l hk hl => neg_injective (hh k l hk hl))
    · exact Or.inl (constant_of_no_up z t s hs hm ht ⟨i,hi⟩ hu)
  · rintro (zero | ⟨i,j,hi,hj,constant | ⟨up,down⟩⟩)
    · exact ⟨0,fun j => by simp [zero j],by simp,by simp⟩
    · let u (k : Fin n) : ℝ := s k
      obtain ⟨z,hz,hm,_⟩ := (AffineLineFour.signed_moment_iff u s).mpr
        ⟨i,j,hi,hj,by simp [u,hi,hj]⟩
      refine ⟨z,hz,hm,?_⟩
      calc
        _ = ∑ k,t i*z k := by
          apply sum_congr rfl
          intro k _
          by_cases hk : s k=0
          · have h0 := sign_eq_zero_iff.mp ((hz k).trans hk)
            simp [h0]
          · rw [constant k i hk (by rw [hi]; decide)]
        _ = 0 := by rw [← mul_sum,hm,mul_zero]
    · obtain ⟨a,ha,ma,ta⟩ := (AffineLineFour.signed_moment_iff t s).mpr up
      obtain ⟨b,hb,mb,tb⟩ := (AffineLineFour.signed_moment_iff (-t) s).mpr down
      refine ⟨a+b,?_,by simp [sum_add_distrib,ma,mb],?_⟩
      · intro k
        rcases lt_trichotomy (a k) 0 with h|h|h
        · have e := (ha k).symm.trans (sign_neg h)
          have h' := sign_eq_neg_one_iff.mp ((hb k).trans e)
          exact (sign_neg (add_neg h h')).trans e.symm
        · have e : s k = 0 := by rw [← ha k,h]; simp
          have h' := sign_eq_zero_iff.mp ((hb k).trans e)
          simp [h,h',e]
        · have e := (ha k).symm.trans (sign_pos h)
          have h' := sign_eq_one_iff.mp ((hb k).trans e)
          exact (sign_pos (add_pos h h')).trans e.symm
      · simp only [Pi.neg_apply,neg_mul,sum_neg_distrib] at tb
        simp only [Pi.add_apply,mul_add,sum_add_distrib,ta]
        linarith

end LeapsInBounds.Proofs.AffineLineFourAll
