module

public import LeapsInBounds.Proofs.AffineLineSweep
import LeapsInBounds.Proofs.AffineLineFour
import Mathlib.Analysis.Convex.Radon
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Three-line clauses in a simple arrangement

In increasing order of the dual abscissae, the middle signed height is
a positive linear combination of the outer two, plus a nonzero offset.
Its sign vectors are described by one clause. Helly's theorem recovers
the complete set of covectors from these three-line clauses.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.AffineSimple

open LineArrangement AffineLineSweep Finset

variable {n : ℕ}

abbrev Signs (n : ℕ) := Fin n → SignType
def value (g : Graphs n) (p : ℝ × ℝ) (i : Fin n) : ℝ := p.2-g.y i p.1
def X (g : Graphs n) (i : Fin n) := -g.m i
def clause (bit : Bool) (a b c : SignType) : Prop :=
  let v : SignType := if bit then 1 else -1
  b=v ∨ a= -v ∨ c= -v

def offset (g : Graphs n) (i j k : Fin n) : ℝ :=
  ((X g k-X g j)*g.b i+(X g j-X g i)*g.b k)/(X g k-X g i)-g.b j

/-- A common zero in the arrangement is preserved by the allowed relabeling
and sign changes. Both the intersection of each pair and the absence of a
common zero on each triple can therefore be used in the graph model. -/
theorem general_graph {A : Arrangement n} (g : Graphs n) (model : HasModel A g) (gen : A.IsGeneral) :
    StrictMono (X g) ∧ ∀ i j k, i<j → j<k → ¬∃ p,value g p i=0 ∧ value g p j=0 ∧ value g p k=0 := by
  obtain ⟨σ,e,he,eq⟩ := model
  have meet (i j : Fin n) (ij : i≠j) : ∃ p,value g p i=0 ∧ value g p j=0 := by
    obtain ⟨p,hp,hq⟩ := gen.1 _ _ (σ.symm.injective.ne ij)
    have mem : (fun r => (A.line r).side p) ∈ A.covectors := ⟨p,rfl⟩
    rw [eq] at mem
    obtain ⟨_,⟨q,rfl⟩,h⟩ := mem
    have H (l : Fin n) (hl : (A.line (σ.symm l)).side p=0) : value g q l=0 := by
      have hh := congrFun h (σ.symm l)
      simp only [Equiv.apply_symm_apply,hl] at hh
      exact sign_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left (he _))
    exact ⟨q,H i hp,H j hq⟩
  refine ⟨?_,?_⟩
  · intro i j ij
    obtain ⟨p,hi,hj⟩ := meet i j ij.ne
    rcases g.sorted i j ij with h|⟨h,b⟩
    · exact neg_lt_neg h
    · simp [value,Graphs.y,h] at hi hj
      linarith
  · rintro i j k ij jk ⟨p,h₁,h₂,h₃⟩
    let s (l : Fin n) := SignType.sign (value g p l)
    have mem : (fun l => e l*s (σ l)) ∈ A.covectors := eq ▸ ⟨s,⟨p,rfl⟩,rfl⟩
    obtain ⟨q,hq⟩ := mem
    have H (l) (hl : value g p l=0) : (A.line (σ.symm l)).side q=0 := by
      simpa [s,hl] using congrFun hq (σ.symm l)
    exact gen.2 _ _ _ (σ.symm.injective.ne ij.ne) (σ.symm.injective.ne jk.ne)
      (σ.symm.injective.ne (ij.trans jk).ne) ⟨q,H _ h₁,H _ h₂,H _ h₃⟩

theorem outer (g : Graphs n) (i k : Fin n) (h : X g i<X g k) (U V : ℝ) :
    ∃ p,value g p i=U ∧ value g p k=V := by
  let d := g.m i-g.m k
  have hd : d≠0 := sub_ne_zero.mpr (neg_lt_neg_iff.mp h).ne'
  let x := (V-U+g.b k-g.b i)/d
  let y := U+g.m i*x+g.b i
  refine ⟨(x,y),?_,?_⟩
  · dsimp [value,Graphs.y,y];ring
  · dsimp [value,Graphs.y,y,x]
    field_simp [hd]
    dsimp [d]
    ring

private theorem coefficients (g : Graphs n) (i j k : Fin n) (h₁ : X g i<X g j) (h₂ : X g j<X g k) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ p,value g p j=a*value g p i+b*value g p k+offset g i j k := by
  let d := X g k-X g i
  have hd : 0<d := sub_pos.mpr (h₁.trans h₂)
  refine ⟨(X g k-X g j)/d,(X g j-X g i)/d,div_pos (sub_pos.mpr h₂) hd,
    div_pos (sub_pos.mpr h₁) hd,fun p => ?_⟩
  unfold offset
  change _ = _ + _ + (_/d - _)
  field_simp [hd.ne']
  dsimp [d,X,value,Graphs.y]
  ring

theorem offset_ne (g : Graphs n) (mono : StrictMono (X g))
    (nog : ∀ i j k, i<j → j<k → ¬∃ p,value g p i=0 ∧ value g p j=0 ∧ value g p k=0)
    (i j k : Fin n) (ij : i<j) (jk : j<k) : offset g i j k≠0 := by
  obtain ⟨a,b,_,_,h⟩ := coefficients g _ _ _ (mono ij) (mono jk)
  obtain ⟨p,hi,hk⟩ := outer g _ _ (mono (ij.trans jk)) 0 0
  intro hz
  exact nog i j k ij jk ⟨p,hi,by simp [h p,hi,hk,hz],hk⟩

private theorem signed_sum (s : Fin 3 → SignType) (D : ℝ) (hd : D≠0) :
    (∃ z : Fin 3 → ℝ, (∀ i,SignType.sign (z i)=s i) ∧ (∑ i,z i)=D) ↔
      ∃ i,s i=SignType.sign D := by
  classical
  constructor
  · rintro ⟨z,hz,h⟩
    by_cases pos : 0<D
    · obtain ⟨i,hi⟩ : ∃ i,0<z i := by
        by_contra! H
        exact pos.not_ge (h ▸ sum_nonpos (fun j _ => H j))
      exact ⟨i,(hz i).symm.trans ((sign_pos hi).trans (sign_pos pos).symm)⟩
    · have neg : D<0 := lt_of_le_of_ne (le_of_not_gt pos) hd
      obtain ⟨i,hi⟩ : ∃ i,z i<0 := by
        by_contra! H
        exact neg.not_ge (h ▸ sum_nonneg (fun j _ => H j))
      exact ⟨i,(hz i).symm.trans ((sign_neg hi).trans (sign_neg neg).symm)⟩
  · rintro ⟨i,hi⟩
    let s' : Fin 4 → SignType := Fin.snoc s (-(SignType.sign D))
    have both : ∃ u v,s' u= -1 ∧ s' v=1 := by
      rcases lt_or_gt_of_ne hd with hd|hd
      · exact ⟨i.castSucc,3,by simpa [s',hi] using sign_neg hd,by change -(SignType.sign D)=1;rw [sign_neg hd];rfl⟩
      · exact ⟨3,i.castSucc,by change -(SignType.sign D)= -1;rw [sign_pos hd],by simpa [s',hi] using sign_pos hd⟩
    obtain ⟨u,v,hu,hv⟩ := both
    obtain ⟨z,hz,hm,_⟩ := (AffineLineFour.signed_moment_iff (fun j => (s' j:ℝ)) s').mpr
      ⟨u,v,hu,hv,by simp [hu,hv]⟩
    have last : SignType.sign (z 3)= -SignType.sign D := hz 3
    have scale : 0 < (-D)/z 3 := by
      rcases lt_or_gt_of_ne hd with neg|pos
      · have p : 0<z 3 := sign_eq_one_iff.mp (by rw [last,sign_neg neg];rfl)
        exact div_pos (neg_pos.mpr neg) p
      · have p : z 3<0 := sign_eq_neg_one_iff.mp (by rw [last,sign_pos pos])
        exact div_pos_of_neg_of_neg (neg_neg_of_pos pos) p
    have nz : z 3≠0 := by intro H; rw [H,div_zero] at scale; exact (lt_irrefl _ scale)
    refine ⟨fun j => ((-D)/z 3)*z j.castSucc,fun j => ?_,?_⟩
    · rw [sign_mul,sign_pos scale,one_mul]
      simpa [s'] using hz j.castSucc
    · rw [← mul_sum]
      have mass : (∑ j : Fin 3,z j.castSucc) = -z 3 := by
        rw [Fin.sum_univ_castSucc] at hm
        exact eq_neg_of_add_eq_zero_left hm
      rw [mass]
      field_simp [nz]

/-- The three signs are feasible precisely when three signed reals sum to
the middle line's offset. This includes a concurrent triple. -/
theorem triple_sum (g : Graphs n) (i j k : Fin n) (ij : X g i<X g j) (jk : X g j<X g k)
    (s : Signs n) :
    (∃ p, SignType.sign (value g p i)=s i ∧ SignType.sign (value g p j)=s j ∧
      SignType.sign (value g p k)=s k) ↔
    ∃ z : Fin 3 → ℝ, (∀ r,SignType.sign (z r)=(![-s i,s j,-s k] : Fin 3 → SignType) r) ∧
      ∑ r,z r=offset g i j k := by
  let D := offset g i j k
  let S : Fin 3 → SignType := ![-s i,s j,-s k]
  change _ ↔ ∃ z : Fin 3 → ℝ,(∀ i,SignType.sign (z i)=S i) ∧ (∑ i,z i)=D
  obtain ⟨a,b,ha,hb,H⟩ := coefficients g _ _ _ ij jk
  constructor
  · rintro ⟨p,hi,hj,hk⟩
    refine ⟨![-(a*value g p i),value g p j,-(b*value g p k)],?_,?_⟩
    · intro r
      fin_cases r <;> simp [S,Left.sign_neg,sign_mul,sign_pos ha,sign_pos hb,hi,hj,hk]
    · simp [Fin.sum_univ_three,D,H p]
      ring
  · rintro ⟨z,hz,hm⟩
    obtain ⟨p,hi,hk⟩ := outer g _ _ (ij.trans jk) (-z 0/a) (-z 2/b)
    have h₀ : SignType.sign (z 0) = -s i := hz 0
    have h₂ : SignType.sign (z 2) = -s k := hz 2
    have hval : value g p j=z 1 := by
      rw [H,hi,hk]
      rw [Fin.sum_univ_three] at hm
      change _+_+D=z 1
      field_simp [ha.ne',hb.ne']
      linarith only [hm]
    refine ⟨p,?_,?_,?_⟩
    · rw [hi,div_eq_mul_inv,sign_mul,Left.sign_neg,h₀,sign_pos (inv_pos.mpr ha),neg_neg,mul_one]
    · exact hval ▸ hz 1
    · rw [hk,div_eq_mul_inv,sign_mul,Left.sign_neg,h₂,sign_pos (inv_pos.mpr hb),neg_neg,mul_one]

theorem triple (g : Graphs n) (i j k : Fin n)
    (ij : X g i<X g j) (jk : X g j<X g k) (nz : offset g i j k≠0) (s : Signs n) :
    (∃ p, SignType.sign (value g p i)=s i ∧ SignType.sign (value g p j)=s j ∧
      SignType.sign (value g p k)=s k) ↔ clause (decide (0 < offset g i j k)) (s i) (s j) (s k) := by
  let D := offset g i j k
  let S : Fin 3 → SignType := ![-s i,s j,-s k]
  have cl : clause (decide (0<D)) (s i) (s j) (s k) ↔ ∃ r,S r=SignType.sign D := by
    rcases lt_or_gt_of_ne nz with h|h
    · have h' : D<0 := h
      simp [clause,h'.not_gt,sign_neg h',S,Fin.exists_fin_succ,or_comm,or_assoc,neg_eq_iff_eq_neg]
    · have h' : 0<D := h
      simp [clause,h',sign_pos h',S,Fin.exists_fin_succ,or_left_comm,neg_eq_iff_eq_neg]
  rw [cl,← signed_sum S D nz]
  exact triple_sum g i j k ij jk s

private theorem convex_side (g : Graphs n) (i : Fin n) (s : SignType) :
    Convex ℝ {p | SignType.sign (value g p i)=s} := by
  intro p hp q hq a b ha hb hab
  change SignType.sign (value g p i)=s at hp
  change SignType.sign (value g q i)=s at hq
  change SignType.sign (value g (a • p+b • q) i)=s
  have aff : value g (a • p+b • q) i=a*value g p i+b*value g q i := by
    simp [value,Graphs.y]
    linear_combination (g.b i)*hab
  rw [aff]
  cases s
  · simp [sign_eq_zero_iff.mp hp,sign_eq_zero_iff.mp hq]
  · apply sign_neg
    have p' := sign_eq_neg_one_iff.mp hp
    have q' := sign_eq_neg_one_iff.mp hq
    rcases eq_or_lt_of_le ha with hh|hh
    · have e : b=1 := by linarith
      simpa [← hh,e] using q'
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hh p') (mul_nonpos_of_nonneg_of_nonpos hb q'.le)
  · apply sign_pos
    have p' := sign_eq_one_iff.mp hp
    have q' := sign_eq_one_iff.mp hq
    rcases eq_or_lt_of_le ha with hh|hh
    · have e : b=1 := by linarith
      simpa [← hh,e] using q'
    · exact add_pos_of_pos_of_nonneg (mul_pos hh p') (mul_nonneg hb q'.le)

/-- Helly's theorem reconstructs the sign system from feasible restrictions
to triples, including parallel and concurrent lines. -/
theorem patterns_iff_triples (hn : 3≤n) (g : Graphs n) (s : Signs n) :
    s ∈ g.patterns ↔ ∀ i j k,i<j → j<k → ∃ p, SignType.sign (value g p i)=s i ∧
      SignType.sign (value g p j)=s j ∧ SignType.sign (value g p k)=s k := by
  constructor
  · rintro ⟨p,rfl⟩ i j k _ _
    exact ⟨p,rfl,rfl,rfl⟩
  · intro H
    let F (i : Fin n) : Set (ℝ × ℝ) := {p | SignType.sign (value g p i)=s i}
    obtain ⟨p,hp⟩ := Convex.helly_theorem (𝕜 := ℝ) (s := (univ : Finset (Fin n))) (F := F)
      (by simpa using hn) (fun i _ => convex_side g i (s i)) (by
        intro I _ hI
        have hI' : I.card=3 := by simpa using hI
        let ord := I.orderIsoOfFin hI'
        let i := (ord 0).val
        let j := (ord 1).val
        let k := (ord 2).val
        have ij : i<j := ord.strictMono (show (0:Fin 3)<1 by decide)
        have jk : j<k := ord.strictMono (show (1:Fin 3)<2 by decide)
        obtain ⟨p,h₁,h₂,h₃⟩ := H i j k ij jk
        refine ⟨p,Set.mem_iInter.mpr (fun z => Set.mem_iInter.mpr fun hz => ?_)⟩
        obtain ⟨l,hl⟩ := ord.surjective (⟨z,hz⟩ : I)
        have he := congrArg Subtype.val hl
        fin_cases l
        · rw [← show i=z from he]; exact h₁
        · rw [← show j=z from he]; exact h₂
        · rw [← show k=z from he]; exact h₃)
    exact ⟨p,funext fun i => Set.mem_iInter.mp (Set.mem_iInter.mp hp i) (mem_univ i)⟩

/-- Membership in the full sign pattern is equivalent to the clauses for all ordered triples. -/
theorem clauses_iff (hn : 3 ≤ n) (g : Graphs n) (mono : StrictMono (X g))
    (nz : ∀ i j k,i<j → j<k → offset g i j k ≠ 0) (s : Signs n) :
    s ∈ g.patterns ↔ ∀ i j k,i<j → j<k →
      clause (decide (0<offset g i j k)) (s i) (s j) (s k) := by
  rw [patterns_iff_triples hn g s]
  constructor
  · intro H i j k ij jk
    exact (triple g i j k (mono ij) (mono jk) (nz _ _ _ ij jk) s).mp (H i j k ij jk)
  · intro H i j k ij jk
    exact (triple g i j k (mono ij) (mono jk) (nz _ _ _ ij jk) s).mpr (H i j k ij jk)

end LeapsInBounds.Proofs.AffineSimple
