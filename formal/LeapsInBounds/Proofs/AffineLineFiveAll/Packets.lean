module

public import LeapsInBounds.Proofs.AffineLineFiveAll.Triples
import Mathlib.Tactic

/-! # Four-point orientation constraints with collinearities

Shear the ordered dual points so that all abscissae are distinct.
The consecutive divided differences on four points either agree
or are strictly monotone. In the latter case at most one is zero. -/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.AffineLineFiveAll

open AffineLineSweep AffineSimple Finset

def validQuad (a b c d : S) : Prop :=
  (a=b ∧ b=c ∧ c=d) ∨ (((a≤b ∧ b≤c ∧ c≤d) ∨ (d≤c ∧ c≤b ∧ b≤a)) ∧
  (a≠0 ∨ b≠0) ∧ (a≠0 ∨ c≠0) ∧ (a≠0 ∨ d≠0) ∧
  (b≠0 ∨ c≠0) ∧ (b≠0 ∨ d≠0) ∧ (c≠0 ∨ d≠0))

instance (a b c d : S) : Decidable (validQuad a b c d) := by unfold validQuad;infer_instance

private theorem signs {x y : ℝ} (h : x<y) :
    SignType.sign x ≤ SignType.sign y ∧ (SignType.sign x≠0 ∨ SignType.sign y≠0) := by
  rcases lt_trichotomy x 0 with neg|rfl|pos
  · rw [sign_neg neg]; exact ⟨bot_le,Or.inl (by decide)⟩
  · rw [sign_zero,sign_pos h]; decide
  · rw [sign_pos pos,sign_pos (pos.trans h)]; decide

private theorem up {a b c d : ℝ} (ab : a<b) (bc : b<c) (cd : c<d) :
    validQuad (SignType.sign a) (SignType.sign b) (SignType.sign c) (SignType.sign d) :=
  Or.inr ⟨Or.inl ⟨(signs ab).1,(signs bc).1,(signs cd).1⟩,
    (signs ab).2,(signs (ab.trans bc)).2,(signs ((ab.trans bc).trans cd)).2,
    (signs bc).2,(signs (bc.trans cd)).2,(signs cd).2⟩

private theorem reverse : ∀ a b c d:S,validQuad a b c d → validQuad d c b a := by decide

private theorem curve_packet {a b c d : ℝ} (ab : a<b) (bc : b<c) (cd : c<d)
    (u v w z : ℝ) :
    validQuad (SignType.sign (curvature a b c u v w)) (SignType.sign (curvature a b d u v z))
      (SignType.sign (curvature a c d u w z)) (SignType.sign (curvature b c d v w z)) := by
  let A := curvature a b c u v w
  let B := curvature a b d u v z
  let C := curvature a c d u w z
  let D := curvature b c d v w z
  change validQuad (SignType.sign A) (SignType.sign B) (SignType.sign C) (SignType.sign D)
  obtain ⟨h1,h2,h3⟩ := packet_identity a b c d u v w z ab bc cd
  change (B-A)*(d-a)=(D-A)*(d-c) at h1
  change (C-B)*(d-a)=(D-A)*(c-b) at h2
  change (D-C)*(d-a)=(D-A)*(b-a) at h3
  have pos : 0<d-a := sub_pos.mpr ((ab.trans bc).trans cd)
  have f {x y t : ℝ} (H : (y-x)*(d-a)=(D-A)*t) (ht : 0<t) :
      (A<D → x<y) ∧ (A=D → x=y) ∧ (D<A → y<x) := by
    constructor
    · intro lt
      apply sub_pos.mp; apply (mul_pos_iff_of_pos_right pos).mp
      rw [H]; exact mul_pos (sub_pos.mpr lt) ht
    · refine ⟨?_,?_⟩
      · intro same
        rw [same,sub_self,zero_mul] at H
        exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right pos.ne')).symm
      · intro lt
        by_contra! h
        have R := mul_nonneg (sub_nonneg.mpr h) pos.le
        rw [H] at R
        exact (not_lt_of_ge R) (mul_neg_of_neg_of_pos (sub_neg.mpr lt) ht)
  have x := f h1 (sub_pos.mpr cd)
  have y := f h2 (sub_pos.mpr bc)
  have z' := f h3 (sub_pos.mpr ab)
  rcases lt_trichotomy A D with lt|eq|gt
  · exact up (x.1 lt) (y.1 lt) (z'.1 lt)
  · exact Or.inl ⟨congrArg _ (x.2.1 eq),congrArg _ (y.2.1 eq),congrArg _ (z'.2.1 eq)⟩
  · exact reverse _ _ _ _ (up (z'.2.2 gt) (y.2.2 gt) (x.2.2 gt))

private theorem shear {n} (g : Graphs n) :
    ∃ t : ℝ,0<t ∧ StrictMono (fun i => t*X g i+g.b i) := by
  let v (i j : Fin n) := |(g.b i-g.b j)/(X g j-X g i)|
  let s := ∑ i,∑ j,v i j
  have nonneg (i) : 0≤∑ j,v i j := sum_nonneg fun j _ => abs_nonneg _
  have s0 : 0≤s := sum_nonneg fun i _ => nonneg i
  refine ⟨s+1,by linarith,?_⟩
  intro i j ij
  rcases sorted g ij with h|⟨h,hh⟩
  · have H : v i j≤s := (single_le_sum (s:=univ) (f:=v i) (fun k _ => abs_nonneg _) (mem_univ j)).trans
        (single_le_sum (s:=univ) (f:=fun i => ∑ j,v i j) (fun k _ => nonneg k) (mem_univ i))
    have less : (g.b i-g.b j)/(X g j-X g i)<s+1 := (le_abs_self _).trans_lt (by linarith only [H])
    have prod := (div_lt_iff₀ (sub_pos.mpr h)).mp less
    dsimp; nlinarith only [prod]
  · dsimp; rw [h]; linarith

private theorem transformed {n} (g : Graphs n) (t : ℝ) (pos : 0<t)
    (f : Fin n → ℝ) (hf : ∀ i,f i=t*X g i+g.b i) (i j k : Fin n)
    (ij : f i<f j) (jk : f j<f k) :
    SignType.sign (det g i j k)=SignType.sign (curvature (f i) (f j) (f k) (g.b i) (g.b j) (g.b k)) := by
  let D := (f k-f j)*g.b i+(f j-f i)*g.b k-(f k-f i)*g.b j
  have stretch : D=t*det g i j k := by dsimp [D,det]; rw [hf i,hf j,hf k]; ring
  have scaled : D=((f j-f i)*(f k-f j)*(f k-f i))*
      curvature (f i) (f j) (f k) (g.b i) (g.b j) (g.b k) := by
    dsimp [D,curvature]
    field_simp [sub_ne_zero.mpr ij.ne',sub_ne_zero.mpr jk.ne',sub_ne_zero.mpr (ij.trans jk).ne'];ring
  have eq := congrArg SignType.sign (stretch.symm.trans scaled)
  simpa only [sign_mul,sign_pos pos,sign_pos (sub_pos.mpr ij),sign_pos (sub_pos.mpr jk),
    sign_pos (sub_pos.mpr (ij.trans jk)),one_mul] using eq

theorem packet {n} (g : Graphs n) {i j k l : Fin n} (ij : i<j) (jk : j<k) (kl : k<l) :
    validQuad (SignType.sign (det g i j k)) (SignType.sign (det g i j l))
      (SignType.sign (det g i k l)) (SignType.sign (det g j k l)) := by
  obtain ⟨t,ht,mono⟩ := shear g
  let f (i : Fin n) := t*X g i+g.b i
  have H (a b c : Fin n) (ab : a<b) (bc : b<c) :=
    transformed g t ht f (fun _ => rfl) a b c (mono ab) (mono bc)
  rw [H _ _ _ ij jk,H _ _ _ ij (jk.trans kl),H _ _ _ (ij.trans jk) kl,H _ _ _ jk kl]
  exact curve_packet (mono ij) (mono jk) (mono kl) _ _ _ _

end LeapsInBounds.Proofs.AffineLineFiveAll
