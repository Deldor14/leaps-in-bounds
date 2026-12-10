module

public import LeapsInBounds.Proofs.CircleInSquareBasic
public import LeapsInBounds.Proofs.CircleInSquare4
import Mathlib.Tactic

/-! # Exact coordinates and convex cells for the eight-circle packing -/

@[expose] public section

namespace LeapsInBounds.Proofs.CircleInSquareEight

structure Q3 where
  a : Int
  b : Int
deriving DecidableEq, Inhabited

noncomputable def Q3.val (u : Q3) : ℝ := u.a + u.b*Real.sqrt 3

def Q3.sub (u v : Q3) : Q3 := ⟨u.a-v.a,u.b-v.b⟩
def Q3.plus (u v : Q3) : Q3 := ⟨u.a+v.a,u.b+v.b⟩
def Q3.sq (u : Q3) : Q3 := ⟨u.a*u.a+3*u.b*u.b,2*u.a*u.b⟩

private theorem root : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)

@[simp] theorem Q3.val_sub (u v : Q3) : (u.sub v).val = u.val-v.val := by simp [Q3.sub,Q3.val];ring
@[simp] theorem Q3.val_plus (u v : Q3) : (u.plus v).val = u.val+v.val := by simp [Q3.plus,Q3.val];ring
@[simp] theorem Q3.val_sq (u : Q3) : u.sq.val = u.val^2 := by
  simp [Q3.sq,Q3.val]
  linear_combination -(u.b:ℝ)^2 * root

def Q3.nonpos (u : Q3) : Bool :=
  if 0≤u.b then decide (u.a≤0 ∧ 3*u.b*u.b≤u.a*u.a)
  else decide (u.a≤0 ∨ u.a*u.a≤3*u.b*u.b)

theorem Q3.nonpos_sound {u : Q3} (h : u.nonpos=true) : u.val≤0 := by
  rcases u with ⟨a,b⟩
  have rootpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have bid : ((b:ℝ)*Real.sqrt 3)^2 = 3*b*b := by
    rw [mul_pow,root];ring
  unfold Q3.nonpos at h
  change (a:ℝ)+b*Real.sqrt 3 ≤ 0
  split at h
  next hb =>
    obtain ⟨ha,hq⟩ := decide_eq_true_eq.mp h
    have ha' : (a:ℝ)≤0 := by exact_mod_cast ha
    have hq' : 3*(b:ℝ)*b≤a*a := by exact_mod_cast hq
    have s : 0≤ (b:ℝ)*Real.sqrt 3 := mul_nonneg (by exact_mod_cast hb) rootpos
    nlinarith only [bid,hq',sq_nonneg ((a:ℝ)+b*Real.sqrt 3),ha',s]
  next hb =>
    change ¬ 0 ≤ b at hb
    have bn : (b:ℝ)≤0 := by exact_mod_cast (show b≤0 by omega)
    have s := mul_nonpos_of_nonpos_of_nonneg bn rootpos
    rcases decide_eq_true_eq.mp h with ha|hq
    · exact add_nonpos (by exact_mod_cast ha) s
    · have hq' : (a:ℝ)*a≤3*b*b := by exact_mod_cast hq
      nlinarith only [bid,hq',sq_nonneg ((a:ℝ)+b*Real.sqrt 3),s]

abbrev Point := ℝ × ℝ
structure Vertex where
  x : Q3
  y : Q3
deriving DecidableEq, Inhabited

noncomputable def Vertex.pt (u : Vertex) : Point := (u.x.val,u.y.val)

def sqDist (p q : Point) := (p.1-q.1)^2+(p.2-q.2)^2

/-- Coordinates are scaled by twelve from the unit square. -/
def bound : Q3 := ⟨288,-144⟩
def radius : Q3 := ⟨-6,6⟩

def close (u v : Vertex) : Bool :=
  ((((u.x.sub v.x).sq).plus (u.y.sub v.y).sq).sub bound).nonpos

theorem close_sound {u v : Vertex} (h : close u v=true) : sqDist u.pt v.pt ≤ bound.val := by
  have v := Q3.nonpos_sound h
  simpa only [Q3.val_sub,Q3.val_sq,Q3.val_plus,sub_nonpos,Vertex.pt,sqDist] using v

def middle (p : Point) : Prop :=
  12-radius.val≤p.1+p.2 ∧ p.1+p.2≤12+radius.val ∧ -radius.val≤p.1-p.2 ∧ p.1-p.2≤radius.val

def inMiddle (v : Vertex) : Bool :=
  ((⟨12,0⟩ : Q3).sub (radius.plus (v.x.plus v.y))).nonpos &&
  ((v.x.plus v.y).sub ((⟨12,0⟩ : Q3).plus radius)).nonpos &&
  ((⟨0,0⟩ : Q3).sub (radius.plus (v.x.sub v.y))).nonpos &&
  ((v.x.sub v.y).sub radius).nonpos

theorem middle_sound {v : Vertex} (h : inMiddle v=true) : middle v.pt := by
  simp only [inMiddle,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  have a := Q3.nonpos_sound h₁
  have b := Q3.nonpos_sound h₂
  have c := Q3.nonpos_sound h₃
  have d := Q3.nonpos_sound h₄
  simp only [Q3.val_sub,Q3.val_plus] at a b c d
  norm_num [Q3.val] at a b c d
  dsimp [middle,Vertex.pt,Q3.val]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sqDist_comm (p q : Point) : sqDist p q=sqDist q p := by unfold sqDist;ring

noncomputable def lerp (t a b : ℝ) := (1-t)*a+t*b
noncomputable def mix (t : ℝ) (p q : Point) : Point := (lerp t p.1 q.1,lerp t p.2 q.2)
def ClosedMix (P : Point → Prop) : Prop :=
  ∀ t,0≤t → t≤1 → ∀ p q,P p → P q → P (mix t p q)

def Hull (V : List Vertex) (p : Point) : Prop :=
  ∀ P : Point → Prop,ClosedMix P → (∀ v∈V,P v.pt) → P p

theorem mix_close (q : Point) (B : ℝ) : ClosedMix (fun p => sqDist p q ≤ B) := by
  intro t ht ht' p r hp hr
  have h := add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hr ht)
  have rem := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (show 0≤sqDist p r by unfold sqDist;positivity)
  dsimp [sqDist,mix,lerp] at *
  nlinarith only [h,rem]

theorem mix_middle : ClosedMix middle := by
  intro t ht ht' p q hp hq
  have calc_interval (a b l u : ℝ) (h₁ : l≤a ∧ a≤u) (h₂ : l≤b ∧ b≤u) :
      l≤lerp t a b ∧ lerp t a b≤u := by
    unfold lerp
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h₁.1),
        mul_nonneg ht (sub_nonneg.mpr h₂.1)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h₁.2),
        mul_nonneg ht (sub_nonneg.mpr h₂.2)]
  have a := calc_interval _ _ _ _ ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩
  have b := calc_interval _ _ _ _ ⟨hp.2.2.1,hp.2.2.2⟩ ⟨hq.2.2.1,hq.2.2.2⟩
  dsimp [middle,mix,lerp] at *
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem hull_close {U V : List Vertex} {p q : Point} (hp : Hull U p) (hq : Hull V q)
    (h : ∀ u∈U,∀ v∈V,close u v=true) : sqDist p q≤bound.val := by
  apply hp _ (mix_close q _)
  intro u hu
  rw [sqDist_comm]
  apply hq _ (mix_close u.pt _)
  intro v hv
  rw [sqDist_comm]
  exact close_sound (h _ hu _ hv)

theorem exists_lerp {a x b : ℝ} (ha : a≤x) (hb : x≤b) :
    ∃ t,0≤t ∧ t≤1 ∧ lerp t a b=x := by
  by_cases eq : a=b
  · exact ⟨0,by norm_num,by norm_num,by simp [lerp];linarith⟩
  · have pos : 0<b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) eq)
    refine ⟨(x-a)/(b-a),div_nonneg (by linarith) pos.le,(div_le_one pos).2 (by linarith),?_⟩
    unfold lerp
    field_simp
    ring

end LeapsInBounds.Proofs.CircleInSquareEight
