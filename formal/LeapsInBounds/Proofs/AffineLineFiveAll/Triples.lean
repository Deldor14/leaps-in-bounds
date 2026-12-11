module

public import LeapsInBounds.Proofs.AffineSimple.Relabel
import LeapsInBounds.Proofs.AffineLineFour
import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic

/-! # Local sign patterns for arbitrary affine lines

Parallel pairs constrain the order of the two signs. For nonparallel
slopes the ordinary three-line clause extends to a zero determinant:
a signed sum vanishes if all terms are zero or if both signs occur. -/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.AffineLineFiveAll

open AffineLineSweep AffineSimple Finset

abbrev S := SignType

def pairOK (a b : S) : Prop := a=1 ∨ b= -1

def zeroOK (s : Fin 3 → S) : Prop :=
  (∀ i,s i=0) ∨ (∃ i,s i= -1) ∧ (∃ j,s j=1)

def localOK (left right : Bool) (d a b c : S) : Prop :=
  if left then pairOK a b ∧ (right → pairOK b c)
  else if right then pairOK b c
  else if d=0 then zeroOK ![-a,b,-c]
  else b=d ∨ a= -d ∨ c= -d

def det {n} (g : Graphs n) (i j k : Fin n) : ℝ :=
  (X g k-X g j)*g.b i+(X g j-X g i)*g.b k-(X g k-X g i)*g.b j

theorem sorted {n} (g : Graphs n) {i j : Fin n} (ij : i<j) :
    X g i<X g j ∨ (X g i=X g j ∧ g.b i<g.b j) := by
  rcases g.sorted i j ij with h|⟨h,b⟩
  · exact Or.inl (neg_lt_neg h)
  · exact Or.inr ⟨congrArg Neg.neg h,b⟩

private theorem pair_sign {x y t : ℝ} (h : x<y) :
    pairOK (SignType.sign (t-x)) (SignType.sign (t-y)) := by
  rcases lt_or_ge x t with pos|neg
  · exact Or.inl (sign_pos (sub_pos.mpr pos))
  · exact Or.inr (sign_neg (sub_neg.mpr (neg.trans_lt h)))

private theorem pair_real {x y : ℝ} (h : x<y) (a b : S) (ok : pairOK a b) :
    ∃ t : ℝ,SignType.sign (t-x)=a ∧ SignType.sign (t-y)=b := by
  rcases ok with rfl|rfl
  · cases b with
    | zero => exact ⟨y,sign_pos (sub_pos.mpr h),by simp⟩
    | neg => exact ⟨(x+y)/2,sign_pos (by linarith),sign_neg (by linarith)⟩
    | pos => exact ⟨y+1,sign_pos (by linarith),sign_pos (by linarith)⟩
  · cases a with
    | zero => exact ⟨x,by simp,sign_neg (sub_neg.mpr h)⟩
    | neg => exact ⟨x-1,sign_neg (by linarith),sign_neg (by linarith)⟩
    | pos => exact ⟨(x+y)/2,sign_pos (by linarith),sign_neg (by linarith)⟩

private theorem three_real {x y z : ℝ} (h : x<y) (h' : y<z) (a b c : S)
    (ab : pairOK a b) (bc : pairOK b c) :
    ∃ t : ℝ,SignType.sign (t-x)=a ∧ SignType.sign (t-y)=b ∧ SignType.sign (t-z)=c := by
  by_cases mid : b=1
  · have ha : a=1 := ab.resolve_right (by rw [mid]; decide)
    obtain ⟨t,tb,tc⟩ := pair_real h' b c bc
    have pos := sign_eq_one_iff.mp (tb.trans mid)
    exact ⟨t,(sign_pos (by linarith : 0<t-x)).trans ha.symm,tb,tc⟩
  · have hc : c= -1 := bc.resolve_left mid
    obtain ⟨t,ta,tb⟩ := pair_real h a b ab
    have le : t≤y := by
      by_contra! h
      exact mid (tb.symm.trans (sign_pos (sub_pos.mpr h)))
    exact ⟨t,ta,tb,(sign_neg (sub_neg.mpr (le.trans_lt h'))).trans hc.symm⟩

private theorem sum_zero (s : Fin 3 → S) :
    (∃ z : Fin 3 → ℝ,(∀ i,SignType.sign (z i)=s i) ∧ ∑ i,z i=0) ↔ zeroOK s := by
  classical
  constructor
  · rintro ⟨z,hz,tot⟩
    by_cases zero : ∀ i,s i=0
    · exact Or.inl zero
    · refine Or.inr ⟨?_,?_⟩
      · by_contra! none
        have nonneg (i) : 0≤z i := by
          by_contra! neg
          exact none i ((hz i).symm.trans (sign_neg neg))
        apply zero; intro i
        have h := single_le_sum (s:=univ) (f:=z) (fun j _ => nonneg j) (mem_univ i)
        exact (hz i).symm.trans (sign_eq_zero_iff.mpr (le_antisymm (tot ▸ h) (nonneg i)))
      · by_contra! none
        have nonpos (i) : z i≤0 := by
          by_contra! pos
          exact none i ((hz i).symm.trans (sign_pos pos))
        apply zero; intro i
        have h := single_le_sum (s:=univ) (f:=fun i => -z i) (fun j _ => neg_nonneg.mpr (nonpos j)) (mem_univ i)
        simp only [sum_neg_distrib,tot,neg_zero] at h
        exact (hz i).symm.trans (sign_eq_zero_iff.mpr (le_antisymm (nonpos i) (by linarith)))
  · rintro (zero|⟨⟨i,hi⟩,⟨j,hj⟩⟩)
    · exact ⟨0,fun i => by simp [zero],by simp⟩
    · obtain ⟨z,hz,tot,_⟩ := (AffineLineFour.signed_moment_iff (fun j => (s j:ℝ)) s).mpr
          ⟨i,j,hi,hj,by simp [hi,hj]⟩
      exact ⟨z,hz,tot⟩

private theorem agree {n} (g : Graphs n) {i j : Fin n} (eq : X g i=X g j) (p : ℝ × ℝ) :
    value g p j=value g p i+g.b i-g.b j := by
  have m : g.m i=g.m j := neg_injective eq
  dsimp [value,Graphs.y]; rw [m]; ring

/-- All three-line cases, allowing coincident directions and a triple crossing. -/
theorem local_iff {n} (g : Graphs n) (s : Signs n) (i j k : Fin n) (ij : i<j) (jk : j<k) :
    (∃ p,SignType.sign (value g p i)=s i ∧ SignType.sign (value g p j)=s j ∧
      SignType.sign (value g p k)=s k) ↔
    localOK (decide (X g i=X g j)) (decide (X g j=X g k)) (SignType.sign (det g i j k))
      (s i) (s j) (s k) := by
  rcases sorted g ij with L|⟨L,LB⟩ <;> rcases sorted g jk with R|⟨R,RB⟩
  · simp only [localOK,decide_eq_false L.ne,decide_eq_false R.ne,Bool.false_eq_true,ite_false]
    have pos := sub_pos.mpr (L.trans R)
    have D : det g i j k=(X g k-X g i)*offset g i j k := by
      dsimp [det,offset]; field_simp [pos.ne']
    rw [D,sign_mul,sign_pos pos,one_mul]
    by_cases h : offset g i j k=0
    · simp only [h,sign_zero,ite_true]
      rw [triple_sum g i j k L R s,h,sum_zero]
    · have h0 := triple g i j k L R h s
      rcases lt_or_gt_of_ne h with neg|pos
      · simpa [clause,neg.not_gt,sign_neg neg] using h0
      · simpa [clause,pos,sign_pos pos] using h0
  · simp only [localOK,decide_eq_false L.ne,decide_eq_true R,Bool.false_eq_true,ite_false,ite_true]
    constructor
    · rintro ⟨p,_,hj,hk⟩; rw [← hj,← hk,agree g R]
      simpa only [add_sub_cancel_right] using pair_sign (t:=value g p j+g.b j) RB
    · intro ok
      obtain ⟨v,hj,hk⟩ := pair_real RB _ _ ok
      let U := (s i:ℝ)
      obtain ⟨p,hi,h⟩ := outer g i j L U (v-g.b j)
      refine ⟨p,by rw [hi]; dsimp [U]; cases s i <;> norm_num,h ▸ hj,?_⟩
      rw [agree g R,h,sub_add_cancel]; exact hk
  · simp only [localOK,decide_eq_true L,decide_eq_false R.ne,ite_true,Bool.false_eq_true,false_implies,and_true]
    constructor
    · rintro ⟨p,hi,hj,_⟩; rw [← hi,← hj,agree g L]
      simpa only [add_sub_cancel_right] using pair_sign (t:=value g p i+g.b i) LB
    · intro ok
      obtain ⟨v,hi,hj⟩ := pair_real LB _ _ ok
      obtain ⟨p,h,hk⟩ := outer g i k (L ▸ R) (v-g.b i) (s k:ℝ)
      refine ⟨p,h ▸ hi,?_,by rw [hk]; cases s k <;> norm_num⟩
      rw [agree g L,h,sub_add_cancel];exact hj
  · simp only [localOK,decide_eq_true L,decide_eq_true R,ite_true,true_implies]
    constructor
    · rintro ⟨p,hi,hj,hk⟩
      have P := pair_sign (t:=value g p i+g.b i) LB
      have Q := pair_sign (t:=value g p j+g.b j) RB
      simp only [add_sub_cancel_right] at P Q
      exact ⟨hi ▸ hj ▸ agree g L p ▸ P,hj ▸ hk ▸ agree g R p ▸ Q⟩
    · rintro ⟨ab,bc⟩
      obtain ⟨t,hi,hj,hk⟩ := three_real LB RB _ _ _ ab bc
      exact ⟨(0,t),by simpa [value,Graphs.y] using hi,by simpa [value,Graphs.y] using hj,
        by simpa [value,Graphs.y] using hk⟩

end LeapsInBounds.Proofs.AffineLineFiveAll
