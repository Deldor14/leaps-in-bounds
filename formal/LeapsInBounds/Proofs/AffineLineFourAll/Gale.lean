module

public import LeapsInBounds.Proofs.AffineLineFourAll.Forms
import Mathlib.Tactic
import Mathlib.Data.Finset.Sort

/-! # Encoding the kernel of two real homogeneous equations

Choose a linear combination of the rows nonzero on every nonzero
column. Dividing the second row by this combination gives a real
threshold per active column. A zero column is free. Only the weak
order of the active thresholds enters the sign criterion.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.AffineLineFourAll

open Finset

abbrev R5 := Fin 5 → ℝ

def Kernel (a b w : R5) : Prop := (∑ i,a i*w i)=0 ∧ (∑ i,b i*w i)=0

private theorem levels (active : Fin 5 → Prop) (t : R5) :
    ∃ c : Code, Dense c ∧ (∀ i,c i≠5 ↔ active i) ∧
      ∀ i j, active i → active j → (c i < c j ↔ t i < t j) := by
  classical
  let V := (univ.filter active).image t
  have hc : V.card ≤ 5 := (card_image_le).trans (card_filter_le ..)
  let ord := V.orderIsoOfFin rfl
  have mem (i) (ha : active i) : t i ∈ V := mem_image.mpr ⟨i,by simp [ha],rfl⟩
  let c (i : Fin 5) : Fin 6 := if h : active i then
    ⟨(ord.symm ⟨t i,mem i h⟩).val,by have := (ord.symm ⟨t i,mem i h⟩).isLt; omega⟩ else 5
  have act (i) : c i≠5 ↔ active i := by
    by_cases h : active i
    · simp only [c,dite_eq_left h,iff_true,h]
      intro he
      have hh := congrArg Fin.val he
      change (ord.symm ⟨t i,mem i h⟩).val = 5 at hh
      have := (ord.symm ⟨t i,mem i h⟩).isLt
      omega
    · simp [c,h]
  refine ⟨c,?_,act,?_⟩
  · intro i k hi hk
    have ai := (act i).mp hi
    have hk' : k.val < (ord.symm ⟨t i,mem i ai⟩).val := by change k.val < (c i).val at hk; simpa [c,ai] using hk
    let l : Fin V.card := ⟨k.val,hk'.trans (ord.symm ⟨t i,mem i ai⟩).isLt⟩
    obtain ⟨j,hj,hv⟩ := mem_image.mp (ord l).property
    have aj := (mem_filter.mp hj).2
    refine ⟨j,Fin.ext ?_⟩
    have eql : (⟨t j,mem j aj⟩ : V) = ord l := Subtype.ext hv
    simp [c,aj,eql,l]
  · intro i j ai aj
    change (c i).val < (c j).val ↔ _
    simp only [c,dite_eq_left ai,dite_eq_left aj]
    exact ord.symm.lt_iff_lt

private theorem admits_levels (c : Code) (t : R5) (s : S5)
    (ord : ∀ i j,c i≠5 → c j≠5 → (c i<c j ↔ t i<t j)) :
    Balanced t (masked c s) ↔ Admits c s := by
  let v := masked c s
  have act (i) (h : v i≠0) : c i≠5 := by intro hi; exact h (by simp [v,masked,hi])
  have eq (i j) (hi : v i≠0) (hj : v j≠0) : c i=c j ↔ t i=t j :=
    by simp only [le_antisymm_iff,← not_lt,ord _ _ (act _ hi) (act _ hj),ord _ _ (act _ hj) (act _ hi)]
  have up : Up t v ↔ ∃ i j,v i = -1 ∧ v j=1 ∧ c i<c j := by
    constructor <;> rintro ⟨i,j,hi,hj,h⟩
    · exact ⟨i,j,hi,hj,(ord i j (act _ (by rw [hi];decide)) (act _ (by rw [hj];decide))).mpr h⟩
    · exact ⟨i,j,hi,hj,(ord i j (act _ (by rw [hi];decide)) (act _ (by rw [hj];decide))).mp h⟩
  have down : Up (-t) v ↔ ∃ i j,v i = -1 ∧ v j=1 ∧ c j<c i := by
    constructor <;> rintro ⟨i,j,hi,hj,h⟩
    · exact ⟨i,j,hi,hj,(ord j i (act _ (by rw [hj];decide)) (act _ (by rw [hi];decide))).mpr (neg_lt_neg_iff.mp h)⟩
    · exact ⟨i,j,hi,hj,neg_lt_neg ((ord j i (act _ (by rw [hj];decide)) (act _ (by rw [hi];decide))).mp h)⟩
  change Balanced t v ↔ _
  unfold Balanced Admits
  change _ ↔ (∀ i,v i=0) ∨ ∃ i j,v i= -1 ∧ v j=1 ∧ _
  rw [up,down]
  have const : (∀ i j,v i≠0 → v j≠0 → t i=t j) ↔ (∀ i j,v i≠0 → v j≠0 → c i=c j) :=
    ⟨fun h i j a b => (eq i j a b).mpr (h i j a b),fun h i j a b => (eq i j a b).mp (h i j a b)⟩
  rw [const]

/-- Every sign description of a two-row kernel has a finite comparison model.
The fifth coordinate is fixed by the sign change. -/
theorem encode (a b : R5) (ind : ∃ i j,a i*b j ≠ a j*b i) :
    ∃ (c : Code) (e : S5), Dense c ∧ Two c ∧ (∀ i,e i≠0) ∧ e 4=1 ∧
    ∀ s : S5, (∃ w : R5, (∀ i,SignType.sign (w i)=s i) ∧ Kernel a b w) ↔
      Admits c (fun i => e i*s i) := by
  classical
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset (univ.image (fun i => -a i/b i))
  let active (i : Fin 5) := a i≠0 ∨ b i≠0
  let f (i : Fin 5) := if active i then a i+k*b i else 1
  have hf i : f i≠0 := by
    by_cases h : active i
    · simp only [f,ite_eq_left h]
      intro hz
      by_cases h₀ : b i=0
      · exact h.elim (fun h₁ => h₁ (by simpa [h₀] using hz)) (fun h₁ => h₁ h₀)
      · exact hk (mem_image.mpr ⟨i,mem_univ _,(div_eq_iff h₀).mpr (by linarith only [hz])⟩)
    · simp [f,h]
  let t (i : Fin 5) := b i/f i
  obtain ⟨c,dense,ac,ord⟩ := levels active t
  let E (i : Fin 5) := f i*f 4
  have ne i : E i≠0 := mul_ne_zero (hf _) (hf _)
  let e (i : Fin 5) := SignType.sign (E i)
  have he (i) : e i≠0 := sign_ne_zero.mpr (ne _)
  have five : e 4=1 := sign_pos (mul_self_pos.mpr (hf 4))
  have two : Two c := by
    obtain ⟨i,j,hij⟩ := ind
    have ai : active i := by by_contra h; simp only [active,not_or,not_not] at h; simp [h.1,h.2] at hij
    have aj : active j := by by_contra h; simp only [active,not_or,not_not] at h; simp [h.1,h.2] at hij
    refine ⟨i,j,(ac i).mpr ai,(ac j).mpr aj,?_⟩
    intro eq
    have te : t i=t j := by
      rcases lt_trichotomy (t i) (t j) with hh|hh|hh
      · exact (eq.not_lt ((ord _ _ ai aj).mpr hh)).elim
      · exact hh
      · exact (eq.not_gt ((ord _ _ aj ai).mpr hh)).elim
    have H := (div_eq_div_iff (hf i) (hf j)).mp te
    simp [f,ai,aj] at H
    exact hij (by linarith only [H])
  let z (w : R5) (i : Fin 5) := if active i then E i*w i else 0
  have mass (w : R5) : ∑ i,z w i = (f 4)*((∑ i,a i*w i)+k*(∑ i,b i*w i)) := by
    simp only [mul_add,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : active i
    · simp only [z,E,ite_eq_left h]
      rw [show f i = a i+k*b i by simp [f,h]]
      ring
    · have h₀ : a i=0 ∧ b i=0 := by simpa [active] using h
      simp [z,h,h₀.1,h₀.2]
  have moment (w : R5) : ∑ i,t i*z w i = (f 4)*(∑ i,b i*w i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : active i
    · simp only [z,ite_eq_left h,t,E]
      field_simp [hf i]
    · have h₀ : a i=0 ∧ b i=0 := by simpa [active] using h
      simp [z,h,h₀.2]
  have iffK (w : R5) : Kernel a b w ↔ (∑ i,z w i)=0 ∧ (∑ i,t i*z w i)=0 := by
    rw [mass,moment]
    simp [Kernel,hf 4]
    intro h
    simp [h]
  have key (s : S5) := admits_levels c t (fun i => e i*s i)
    (fun i j hi hj => ord i j ((ac i).mp hi) ((ac j).mp hj))
  refine ⟨c,e,dense,two,he,five,fun s => ?_⟩
  rw [← key,← balanced_iff]
  constructor
  · rintro ⟨w,hs,hw⟩
    refine ⟨z w,?_,(iffK w).mp hw⟩
    intro i
    by_cases hi : active i
    · simp [z,hi,masked,(ac i).mpr hi,sign_mul,e,hs]
    · have eq : c i=5 := by simpa using mt (ac i).mp hi
      simp [z,hi,masked,eq]
  · rintro ⟨u,hu,hm,ht⟩
    let w (i : Fin 5) := if active i then u i/E i else (s i : ℝ)
    have hw (i) : z w i=u i := by
      by_cases hi : active i
      · simp only [z,w,ite_eq_left hi]
        field_simp [ne i]
      · have eq : c i=5 := by simpa using mt (ac i).mp hi
        have h0 := sign_eq_zero_iff.mp (by simpa [masked,eq] using hu i)
        simp [z,hi,h0]
    refine ⟨w,?_,(iffK w).mpr (by simpa only [hw] using And.intro hm ht)⟩
    intro i
    by_cases hi : active i
    · have heq : E i*w i=u i := by simpa [z,hi] using hw i
      have h := hu i
      rw [← heq,sign_mul] at h
      exact mul_left_cancel₀ (he i) (show e i*SignType.sign (w i)=e i*s i by simpa [masked,(ac i).mpr hi,e] using h)
    · simp only [w,ite_eq_right hi]
      cases (s i) <;> norm_num

end LeapsInBounds.Proofs.AffineLineFourAll
