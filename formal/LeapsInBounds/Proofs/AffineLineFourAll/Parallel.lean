module

public import LeapsInBounds.Proofs.AffineLineFourAll.Plane
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.DenselyOrdered

/-! # The single type of four parallel lines -/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.AffineLineFourAll

open LineArrangement Finset

def parallelPatterns : Set S4 := Set.range fun x : ℝ => fun i => SignType.sign (x-(i.val:ℝ))

private theorem cut (u v : Fin 4 → ℝ) (hu : StrictMono u) (hv : StrictMono v) (x : ℝ) :
    ∃ y, ∀ i, SignType.sign (x-u i)=SignType.sign (y-v i) := by
  classical
  by_cases eq : ∃ i,u i=x
  · obtain ⟨j,rfl⟩ := eq
    exact ⟨v j,fun i => by simp [sign_apply,sub_neg,sub_pos,hu.lt_iff_lt,hv.lt_iff_lt]⟩
  let L := (univ.filter fun i => u i<x).image v
  let U := (univ.filter fun i => x<u i).image v
  obtain ⟨y,lo,hi⟩ := L.exists_between' U (by
    rintro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact hv (hu.lt_iff_lt.mp ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2)))
  refine ⟨y,fun i => ?_⟩
  rcases lt_or_gt_of_ne (show u i≠x from fun h => eq ⟨i,h⟩) with h|h
  · rw [sign_pos (sub_pos.mpr h),sign_pos (sub_pos.mpr (lo _ (mem_image.mpr ⟨i,by simp [h],rfl⟩)))]
  · rw [sign_neg (sub_neg.mpr h),sign_neg (sub_neg.mpr (hi _ (mem_image.mpr ⟨i,by simp [h],rfl⟩)))]

theorem parallel_model (A : Arrangement 4) (par : ∀ i,det (A.line 0) (A.line i)=0) :
    Rel parallelPatterns A.covectors := by
  classical
  let L := A.line 0
  have prop (i : Fin 4) : ∃ k : ℝ, k≠0 ∧ (A.line i).a=k*L.a ∧ (A.line i).b=k*L.b := by
    have H := par i
    change L.a*(A.line i).b-(A.line i).a*L.b=0 at H
    obtain ⟨k,ha,hb⟩ : ∃ k : ℝ, (A.line i).a=k*L.a ∧ (A.line i).b=k*L.b := by
      rcases L.nondegenerate with la|lb
      · refine ⟨(A.line i).a/L.a,by field_simp [la],?_⟩
        field_simp [la]
        linarith only [H]
      · refine ⟨(A.line i).b/L.b,?_,by field_simp [lb]⟩
        field_simp [lb]
        linarith only [H]
    exact ⟨k,fun hz => (A.line i).nondegenerate.elim
      (fun h => h (by simp [ha,hz])) (fun h => h (by simp [hb,hz])),ha,hb⟩
  choose k hk ha hb using prop
  let r (i : Fin 4) := (A.line i).c/k i
  let q (p : ℝ × ℝ) := L.a*p.1+L.b*p.2
  have onto : Function.Surjective q := by
    intro x
    rcases L.nondegenerate with la|lb
    · exact ⟨(x/L.a,0),by dsimp [q]; field_simp [la]; ring⟩
    · exact ⟨(0,x/L.b),by dsimp [q]; field_simp [lb]; ring⟩
  let e (i : Fin 4) := SignType.sign (k i)
  have he (i) : e i≠0 := sign_ne_zero.mpr (hk _)
  have side (p) (i) : (A.line i).side p = e i*SignType.sign (q p-r i) := by
    change SignType.sign _ = SignType.sign (k i)*_
    rw [← sign_mul]
    congr 1
    dsimp [q,r]
    rw [ha i,hb i]
    field_simp [hk i]
  have inj : Function.Injective r := by
    intro i j eq
    by_contra hn
    obtain ⟨p,hp,hq⟩ := A.distinct i j hn
    rw [side,eq] at hp
    rw [side] at hq
    exact hq (mul_eq_zero_of_right _ ((mul_eq_zero.mp hp).resolve_left (he i)))
  let σ := Tuple.sort r
  have sorted : StrictMono (r ∘ σ) := (Tuple.monotone_sort r).strictMono_of_injective (inj.comp σ.injective)
  let t (i : Fin 4) : ℝ := i.val
  have ht : StrictMono t := fun i j h => by dsimp [t]; exact_mod_cast (show i.val < j.val from h)
  refine ⟨σ.symm,e,he,Set.ext fun s => ?_⟩
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨x,hx⟩ := cut (r ∘ σ) t sorted ht (q p)
    refine ⟨_,⟨x,rfl⟩,funext fun i => ?_⟩
    dsimp only
    rw [side]
    unfold twist
    congr 1
    simpa [t] using (hx (σ.symm i)).symm
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    obtain ⟨y,hy⟩ := cut t (r ∘ σ) ht sorted x
    obtain ⟨p,rfl⟩ := onto y
    refine ⟨p,funext fun i => ?_⟩
    dsimp only
    rw [side]
    unfold twist
    congr 1
    simpa [t] using (hy (σ.symm i)).symm

end LeapsInBounds.Proofs.AffineLineFourAll
