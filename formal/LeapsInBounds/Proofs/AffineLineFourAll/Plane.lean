module

public import LeapsInBounds.Proofs.AffineLineFourAll.Gale
import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation

/-! # Five homogeneous coordinates of four affine lines

Adjoin the homogeneous coordinate at infinity. A nonparallel pair of
lines and this fifth coordinate form a basis, so the five signed
coordinates are exactly the kernel of two independent linear equations.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.AffineLineFourAll

open LineArrangement Finset

abbrev Point3 := ℝ × ℝ × ℝ

def val (l : Line) (p : Point3) : ℝ := l.a*p.1+l.b*p.2.1-l.c*p.2.2
def H (A : Arrangement 4) (p : Point3) : R5 := Fin.snoc (fun i => val (A.line i) p) p.2.2
def det (l m : Line) := l.a*m.b - m.a*l.b

private theorem separates (A : Arrangement 4) (i j : Fin 5) (hne : i≠j) :
    ∃ p,H A p i=0 ∧ H A p j ≠ 0 := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact (hne rfl).elim
    | cast j =>
      let l := A.line j
      refine ⟨(l.a,l.b,0),rfl,?_⟩
      rw [H,Fin.snoc_castSucc]
      change l.a*l.a + l.b*l.b - l.c*0 ≠ 0
      rcases l.nondegenerate with ha|hb
      · nlinarith [sq_pos_of_ne_zero ha,sq_nonneg l.b]
      · nlinarith [sq_pos_of_ne_zero hb,sq_nonneg l.a]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      let l := A.line i
      rcases l.nondegenerate with ha|hb
      · refine ⟨(l.c/l.a,0,1),?_,by change (1:ℝ) ≠ 0; norm_num⟩
        rw [H,Fin.snoc_castSucc]
        change l.a*(l.c/l.a)+l.b*0-l.c*1=0
        field_simp [ha]; ring
      · refine ⟨(0,l.c/l.b,1),?_,by change (1:ℝ) ≠ 0; norm_num⟩
        rw [H,Fin.snoc_castSucc]
        change l.a*0+l.b*(l.c/l.b)-l.c*1=0
        field_simp [hb]; ring
    | cast j =>
      obtain ⟨p,hp,hq⟩ := A.distinct i j (fun e => hne (congrArg Fin.castSucc e))
      refine ⟨(p.1,p.2,1),?_,?_⟩
      · simpa [H,val,Line.side,sign_eq_zero_iff] using hp
      · simpa [H,val,Line.side,sign_eq_zero_iff] using hq

private theorem coordinates (A : Arrangement 4) (hd : det (A.line 0) (A.line 1)≠0) :
    ∃ a b : R5, (∃ i j,a i*b j ≠ a j*b i) ∧ ∀ w, Kernel a b w ↔ ∃ p,H A p=w := by
  let L := A.line 0
  let M := A.line 1
  let D := det L M
  have d0 : D ≠ 0 := hd
  let u (i : Fin 4) := ((A.line i).a*M.b-(A.line i).b*M.a)/D
  let v (i : Fin 4) := (L.a*(A.line i).b-L.b*(A.line i).a)/D
  let g (i : Fin 4) := u i*L.c + v i*M.c - (A.line i).c
  have eval (i : Fin 4) (p : Point3) : val (A.line i) p =
      u i*val L p + v i*val M p + g i*p.2.2 := by
    dsimp only [val,g,u,v]
    field_simp [d0]
    dsimp only [D,det]
    ring
  let a : R5 := ![u 2,v 2,-1,0,g 2]
  let b : R5 := ![u 3,v 3,0,-1,g 3]
  refine ⟨a,b,⟨2,3,by norm_num [a,b]⟩,fun w => ?_⟩
  have expr : Kernel a b w ↔
      (w 2 = u 2*w 0+v 2*w 1+g 2*w 4 ∧ w 3 = u 3*w 0+v 3*w 1+g 3*w 4) := by
    simp [Kernel,a,b,Fin.sum_univ_succ]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [expr]
  constructor
  · rintro ⟨h₂,h₃⟩
    let x := w 0+L.c*w 4
    let y := w 1+M.c*w 4
    let p : Point3 := ((M.b*x-L.b*y)/D,(L.a*y-M.a*x)/D,w 4)
    have hL : val L p = w 0 := by
      simp only [val,p,x,y]
      field_simp [d0]
      dsimp only [D,det]
      ring
    have hM : val M p = w 1 := by
      simp only [val,p,x,y]
      field_simp [d0]
      dsimp only [D,det]
      ring
    refine ⟨p,funext fun j => ?_⟩
    fin_cases j
    · exact hL
    · exact hM
    · exact (eval 2 p).trans (by simpa [hL,hM] using h₂.symm)
    · exact (eval 3 p).trans (by simpa [hL,hM] using h₃.symm)
    · rfl
  · rintro ⟨p,rfl⟩
    exact ⟨eval 2 p,eval 3 p⟩

private theorem affine_slice (A : Arrangement 4) (a b : R5)
    (ker : ∀ w, Kernel a b w ↔ ∃ p,H A p=w) (s : S4) :
    s ∈ A.covectors ↔ ∃ w : R5, (∀ i,SignType.sign (w i)=(Fin.snoc s 1 : S5) i) ∧ Kernel a b w := by
  constructor
  · rintro ⟨p,rfl⟩
    let q : Point3 := (p.1,p.2,1)
    refine ⟨H A q,?_,(ker _).mpr ⟨q,rfl⟩⟩
    intro i
    induction i using Fin.lastCases with
    | last => change SignType.sign (1:ℝ) = 1; norm_num
    | cast i => simp [q,H,val,Line.side]
  · rintro ⟨w,hs,hw⟩
    obtain ⟨p,rfl⟩ := (ker _).mp hw
    have ht : 0 < p.2.2 := sign_eq_one_iff.mp (hs 4)
    refine ⟨(p.1/p.2.2,p.2.1/p.2.2),funext fun i => ?_⟩
    change SignType.sign (_ * _ + _ * _ - _) = s i
    have eq : (A.line i).a*(p.1/p.2.2)+(A.line i).b*(p.2.1/p.2.2)-(A.line i).c =
        (p.2.2)⁻¹*val (A.line i) p := by
      dsimp [val];field_simp [ht.ne']
    rw [eq,sign_mul,sign_pos (inv_pos.mpr ht),one_mul]
    simpa only [H,Fin.snoc_castSucc] using hs i.castSucc

theorem essential_model (A : Arrangement 4) (hd : det (A.line 0) (A.line 1)≠0) :
    ∃ c : Code, Dense c ∧ Rich c ∧ Two c ∧ Rel (patterns c) A.covectors := by
  obtain ⟨a,b,ind,ker⟩ := coordinates A hd
  obtain ⟨c,e,dense,two,he,h4,enc⟩ := encode a b ind
  refine ⟨c,dense,?_,two,?_⟩
  · intro i j ij
    obtain ⟨p,hi,hj⟩ := separates A i j ij
    let w := H A p
    let s (l : Fin 5) := SignType.sign (w l)
    refine ⟨fun l => e l*s l,(enc s).mp ⟨w,fun _ => rfl,(ker _).mpr ⟨p,rfl⟩⟩,?_,?_⟩
    · simp [w,s,hi]
    · exact mul_ne_zero (he _) (sign_ne_zero.mpr hj)
  · apply Rel.symm
    apply rel_of_iff (Equiv.refl _) (fun i => e i.castSucc) (fun _ => he _)
    intro s
    have hsn : Fin.snoc (twist (Equiv.refl _) (fun i => e i.castSucc) s) (1 : SignType) =
        fun i => e i*(Fin.snoc s 1 : S5) i := by
      funext i
      induction i using Fin.lastCases with
      | last => change 1 = e 4*1; rw [h4,one_mul]
      | cast i => simp [twist]
    change Admits c (Fin.snoc _ _) ↔ s ∈ A.covectors
    rw [hsn,← enc,← affine_slice A a b ker]

end LeapsInBounds.Proofs.AffineLineFourAll
