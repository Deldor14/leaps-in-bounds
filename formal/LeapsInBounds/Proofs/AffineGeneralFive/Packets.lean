module

public import LeapsInBounds.Proofs.AffineGeneralFive.Triples
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # The rank-three signotope condition on four ordered directions

The second divided differences of four points, taken three at a time
in lexicographic order, form a monotone sequence in one direction or
the other. This forces at most one change of sign.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.AffineGeneralFive

abbrev Word := Fin 10 → Bool
def triples : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
  ![(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]

def steps (a b c d : Bool) : Prop := (a≤b ∧ b≤c ∧ c≤d) ∨ (d≤c ∧ c≤b ∧ b≤a)

def consistent (w : Word) : Prop :=
  steps (w 0) (w 1) (w 3) (w 6) ∧ steps (w 0) (w 2) (w 4) (w 7) ∧
  steps (w 1) (w 2) (w 5) (w 8) ∧ steps (w 3) (w 4) (w 5) (w 9) ∧
  steps (w 6) (w 7) (w 8) (w 9)

def accepts (w : Word) (s : Signs) : Prop :=
  ∀ r, clause (w r) (s (triples r).1) (s (triples r).2.1) (s (triples r).2.2)

def word (g : G) : Word :=
  fun r => decide (0<offset g (triples r).1 (triples r).2.1 (triples r).2.2)

theorem word_patterns (g : G) (mono : StrictMono (X g))
    (nz : ∀ i j k,i<j → j<k → offset g i j k≠0) :
    g.patterns = {s | accepts (word g) s} := by
  ext s
  rw [clauses_iff g mono nz]
  constructor
  · intro H r
    have order : ∀ r, (triples r).1 < (triples r).2.1 ∧ (triples r).2.1 < (triples r).2.2 := by decide
    exact H _ _ _ (order r).1 (order r).2
  · intro H i j k ij jk
    have all : ∀ i j k : Fin 5,i<j → j<k → ∃ r,triples r=(i,j,k) := by decide
    obtain ⟨r,hr⟩ := all i j k ij jk
    have h := H r
    simpa [word,hr] using h

private def curvature (a b c u v w : ℝ) : ℝ := ((w-v)/(c-b)-(v-u)/(b-a))/(c-a)

private theorem sign_curve (g : G) (i j k : Fin 5) (hi : X g i<X g j) (hj : X g j<X g k) :
    (0<offset g i j k) ↔ 0<curvature (X g i) (X g j) (X g k) (g.b i) (g.b j) (g.b k) := by
  have prod : offset g i j k = (X g j-X g i)*(X g k-X g j)*
      curvature (X g i) (X g j) (X g k) (g.b i) (g.b j) (g.b k) := by
    unfold offset curvature
    field_simp [sub_ne_zero.mpr hi.ne',sub_ne_zero.mpr hj.ne',sub_ne_zero.mpr (hi.trans hj).ne']
    ring
  rw [prod,mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj))]

private theorem packet_identity (a b c d u v w z : ℝ) (ab : a<b) (bc : b<c) (cd : c<d) :
    let A := curvature a b c u v w
    let B := curvature a b d u v z
    let C := curvature a c d u w z
    let D := curvature b c d v w z
    (B-A)*(d-a)=(D-A)*(d-c) ∧ (C-B)*(d-a)=(D-A)*(c-b) ∧ (D-C)*(d-a)=(D-A)*(b-a) := by
  dsimp only [curvature]
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  constructor
  · field_simp [sub_ne_zero.mpr ab.ne',sub_ne_zero.mpr bc.ne',sub_ne_zero.mpr cd.ne',
      sub_ne_zero.mpr ac.ne',sub_ne_zero.mpr bd.ne',sub_ne_zero.mpr ad.ne']
    ring
  · constructor <;> field_simp [sub_ne_zero.mpr ab.ne',sub_ne_zero.mpr bc.ne',sub_ne_zero.mpr cd.ne',
      sub_ne_zero.mpr ac.ne',sub_ne_zero.mpr bd.ne',sub_ne_zero.mpr ad.ne'] <;> ring

private theorem bit_mono {a b : ℝ} (h : a≤b) : decide (0<a) ≤ decide (0<b) := by
  by_cases ha : 0<a
  · simp [ha,ha.trans_le h]
  · simp [ha]

private theorem packet (g : G) (mono : StrictMono (X g)) (i j k l : Fin 5)
    (ij : i<j) (jk : j<k) (kl : k<l) :
    steps (decide (0<offset g i j k)) (decide (0<offset g i j l))
      (decide (0<offset g i k l)) (decide (0<offset g j k l)) := by
  have ab := mono ij
  have bc := mono jk
  have cd := mono kl
  rw [decide_eq_decide.mpr (sign_curve g _ _ _ ab bc),decide_eq_decide.mpr (sign_curve g _ _ _ ab (bc.trans cd)),
    decide_eq_decide.mpr (sign_curve g _ _ _ (ab.trans bc) cd),decide_eq_decide.mpr (sign_curve g _ _ _ bc cd)]
  let A := curvature (X g i) (X g j) (X g k) (g.b i) (g.b j) (g.b k)
  let D := curvature (X g j) (X g k) (X g l) (g.b j) (g.b k) (g.b l)
  obtain ⟨h₁,h₂,h₃⟩ := packet_identity _ _ _ _ (g.b i) (g.b j) (g.b k) (g.b l) ab bc cd
  have pos := sub_pos.mpr ((ab.trans bc).trans cd)
  have f {u v t : ℝ} (h : (v-u)*(X g l-X g i)=(D-A)*t) (ht : 0≤t) (ad : A≤D) : u≤v := by
    apply sub_nonneg.mp
    apply (mul_nonneg_iff_of_pos_right pos).mp
    rw [h]
    exact mul_nonneg (sub_nonneg.mpr ad) ht
  have f' {u v t : ℝ} (h : (v-u)*(X g l-X g i)=(D-A)*t) (ht : 0≤t) (ad : D≤A) : v≤u := by
    apply sub_nonpos.mp
    by_contra ht'
    have hp := mul_pos (lt_of_not_ge ht') pos
    rw [h] at hp
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ad) ht)) hp
  rcases le_total A D with h|h
  · exact Or.inl ⟨bit_mono (f h₁ (sub_nonneg.mpr cd.le) h),bit_mono (f h₂ (sub_nonneg.mpr bc.le) h),
      bit_mono (f h₃ (sub_nonneg.mpr ab.le) h)⟩
  · exact Or.inr ⟨bit_mono (f' h₃ (sub_nonneg.mpr ab.le) h),bit_mono (f' h₂ (sub_nonneg.mpr bc.le) h),
      bit_mono (f' h₁ (sub_nonneg.mpr cd.le) h)⟩

theorem word_consistent (g : G) (mono : StrictMono (X g)) : consistent (word g) := by
  exact ⟨packet g mono 0 1 2 3 (by decide) (by decide) (by decide),
    packet g mono 0 1 2 4 (by decide) (by decide) (by decide),
    packet g mono 0 1 3 4 (by decide) (by decide) (by decide),
    packet g mono 0 2 3 4 (by decide) (by decide) (by decide),
    packet g mono 1 2 3 4 (by decide) (by decide) (by decide)⟩

end LeapsInBounds.Proofs.AffineGeneralFive
