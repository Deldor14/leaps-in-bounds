module

public import LeapsInBounds.Proofs.AffineLineFiveAll.Packets
import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic

/-! # Encoding parallel slope blocks and triple orientations

A five-line arrangement has four adjacent slope comparisons and ten
ordered triples. Helly's theorem reconstructs its sign patterns from
these data. The recursive list keeps forced parallel orientations
fixed, then tests the five four-point conditions. -/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineLineFiveAll

open AffineLineSweep AffineSimple Finset

abbrev T := Fin 5 × Fin 5 × Fin 5
abbrev Code := Fin 16 × List S

def ts : Fin 10 → T :=
  ![(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]

def par (m : Fin 16) (i j : Fin 5) : Bool :=
  decide (∀ a : Fin 4,i≤a.castSucc → a.succ≤j → m.val.testBit a.val=false)

def options (m : Fin 16) (t : T) : List S :=
  if par m t.1 t.2.1 then (if par m t.2.1 t.2.2 then [0] else [-1])
  else if par m t.2.1 t.2.2 then [1] else [-1,0,1]

def atSign (w : List S) (i : Nat) : S := w[i]?.getD 0

def validThree (a b c : S) : Prop :=
  (a=b ∧ b=c) ∨ (((a≤b ∧ b≤c) ∨ (c≤b ∧ b≤a)) ∧ (a≠0 ∨ b≠0) ∧ (a≠0 ∨ c≠0) ∧ (b≠0 ∨ c≠0))

instance (a b c : S) : Decidable (validThree a b c) := by unfold validThree;infer_instance

private theorem tail3 : ∀ a b c d : S,validQuad a b c d → validThree b c d := by decide

/-- Prepending a sign only needs to check packets in which it is the first
or second known entry. Thus impossible suffixes never enter the catalog. -/
def keep (w : List S) : Bool :=
  match w.length with
  | 10 => decide (validQuad (atSign w 0) (atSign w 1) (atSign w 3) (atSign w 6) ∧ validQuad (atSign w 0) (atSign w 2) (atSign w 4) (atSign w 7))
  | 9 => decide (validThree (atSign w 0) (atSign w 2) (atSign w 5) ∧ validQuad (atSign w 0) (atSign w 1) (atSign w 4) (atSign w 7))
  | 8 => decide (validThree (atSign w 0) (atSign w 2) (atSign w 5) ∧ validThree (atSign w 0) (atSign w 3) (atSign w 6))
  | 7 => decide (validQuad (atSign w 0) (atSign w 1) (atSign w 2) (atSign w 6))
  | 6 => decide (validThree (atSign w 0) (atSign w 1) (atSign w 5))
  | 4 => decide (validQuad (atSign w 0) (atSign w 1) (atSign w 2) (atSign w 3))
  | 3 => decide (validThree (atSign w 0) (atSign w 1) (atSign w 2))
  | _ => true

private def Kept : List S → Prop
  | [] => True
  | x::xs => keep (x::xs)=true ∧ Kept xs

private theorem kept10 (s : Fin 10 → S)
    (h0 : validQuad (s 0) (s 1) (s 3) (s 6))
    (h1 : validQuad (s 0) (s 2) (s 4) (s 7))
    (h2 : validQuad (s 1) (s 2) (s 5) (s 8))
    (h3 : validQuad (s 3) (s 4) (s 5) (s 9))
    (h4 : validQuad (s 6) (s 7) (s 8) (s 9))
    : Kept (List.ofFn s) :=
  ⟨decide_eq_true (⟨h0,h1⟩),
   decide_eq_true (⟨tail3 _ _ _ _ h0,h2⟩),
   decide_eq_true (⟨tail3 _ _ _ _ h1,tail3 _ _ _ _ h2⟩),
   decide_eq_true (h3),
   decide_eq_true (tail3 _ _ _ _ h3),
   rfl,
   decide_eq_true (h4),
   decide_eq_true (tail3 _ _ _ _ h4),
   rfl,
   rfl,
   trivial⟩

def words (m : Fin 16) : List T → List (List S)
  | [] => [[]]
  | t::rest => (options m t).flatMap (fun x => ((words m rest).map (x :: ·)).filter keep)

def catalog (m : Fin 16) : List (List S) := words m (List.ofFn ts)

def accepts (v : Code) (s : Signs 5) : Prop := ∀ r : Fin 10,
  let t:=ts r
  localOK (par v.1 t.1 t.2.1) (par v.1 t.2.1 t.2.2) (atSign v.2 r.val)
    (s t.1) (s t.2.1) (s t.2.2)

private theorem bits : ∀ a b c d : Bool,∃ m : Fin 16,∀ j : Fin 4,
    m.val.testBit j.val=(![a,b,c,d] : Fin 4 → Bool) j := by decide

private theorem mask (g : Graphs 5) : ∃ m : Fin 16,∀ i j : Fin 5,i<j →
    par m i j=decide (X g i=X g j) := by
  let f (a : Fin 4) := decide (X g a.castSucc ≠ X g a.succ)
  obtain ⟨m,hm⟩ := bits (f 0) (f 1) (f 2) (f 3)
  have f' : ![f 0,f 1,f 2,f 3]=f := by funext a;fin_cases a <;> rfl
  rw [f'] at hm
  have ab (i j : Fin 5) (ij : i<j) : X g i≤X g j := (sorted g ij).elim (·.le) (·.1.le)
  have l0 := ab 0 1 (by decide)
  have l1 := ab 1 2 (by decide)
  have l2 := ab 2 3 (by decide)
  have l3 := ab 3 4 (by decide)
  refine ⟨m,?_⟩
  intro i j ij
  simp only [par,hm,f,decide_eq_decide]
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [Fin.forall_fin_succ]
  all_goals grind

private theorem actual_option (g : Graphs 5) (m : Fin 16)
    (eq : ∀ i j:Fin 5,i<j → par m i j=decide (X g i=X g j)) (i j k : Fin 5)
    (ij : i<j) (jk : j<k) : SignType.sign (det g i j k) ∈ options m (i,j,k) := by
  simp only [options,eq i j ij,eq j k jk]
  rcases sorted g ij with L|⟨L,LB⟩ <;> rcases sorted g jk with R|⟨R,RB⟩
  · rcases SignType.trichotomy (SignType.sign (det g i j k)) with h|h|h <;> simp [L.ne,R.ne,h]
  · have D : det g i j k=(X g j-X g i)*(g.b k-g.b j) := by unfold det; rw [← R];ring
    simp only [decide_eq_false L.ne,decide_eq_true R,ite_true,Bool.false_eq_true,ite_false,List.mem_singleton]
    rw [D]; exact sign_pos (mul_pos (sub_pos.mpr L) (sub_pos.mpr RB))
  · have D : det g i j k=(X g k-X g j)*(g.b i-g.b j) := by unfold det; rw [L];ring
    simp [L,R.ne,D,sign_neg (mul_neg_of_pos_of_neg (sub_pos.mpr R) (sub_neg.mpr LB))]
  · simp [L,R,det]

private theorem words_mem (m : Fin 16) (F : T → S) (l : List T)
    (H : ∀ t∈l,F t ∈ options m t) (K : Kept (l.map F)) : l.map F ∈ words m l := by
  induction l with
  | nil => simp [words]
  | cons t l ih =>
    exact List.mem_flatMap.mpr ⟨F t,H t (by simp),List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨l.map F,ih (fun u hu => H u (by simp [hu])) K.2,rfl⟩,K.1⟩⟩

theorem encode (g : Graphs 5) :
    ∃ (m : Fin 16) (w : List S), w ∈ catalog m ∧ g.patterns={s | accepts (m,w) s} := by
  classical
  obtain ⟨m,M⟩ := mask g
  let F (t:T) := SignType.sign (det g t.1 t.2.1 t.2.2)
  let w := (List.ofFn ts).map F
  have atW (i : Fin 10) : atSign w i.val=F (ts i) := by fin_cases i <;> rfl
  have ord : ∀ i : Fin 10,(ts i).1<(ts i).2.1 ∧ (ts i).2.1<(ts i).2.2 := by decide
  have every : ∀ i j k:Fin 5,i<j → j<k → ∃ r,ts r=(i,j,k) := by decide
  refine ⟨m,w,words_mem m F _ ?_ ?_,?_⟩
  · intro t h
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp h
    exact actual_option g m M _ _ _ (ord r).1 (ord r).2
  · have A := packet g (i:=0) (j:=1) (k:=2) (l:=3) (by decide) (by decide) (by decide)
    have B := packet g (i:=0) (j:=1) (k:=2) (l:=4) (by decide) (by decide) (by decide)
    have C := packet g (i:=0) (j:=1) (k:=3) (l:=4) (by decide) (by decide) (by decide)
    have D := packet g (i:=0) (j:=2) (k:=3) (l:=4) (by decide) (by decide) (by decide)
    have E := packet g (i:=1) (j:=2) (k:=3) (l:=4) (by decide) (by decide) (by decide)
    exact kept10 (fun r => F (ts r)) A B C D E
  · ext s
    have link (r : Fin 10) :
        (let t:=ts r; localOK (par m t.1 t.2.1) (par m t.2.1 t.2.2) (atSign w r.val)
          (s t.1) (s t.2.1) (s t.2.2)) ↔ ∃ p,SignType.sign (value g p (ts r).1)=s (ts r).1 ∧
          SignType.sign (value g p (ts r).2.1)=s (ts r).2.1 ∧ SignType.sign (value g p (ts r).2.2)=s (ts r).2.2 := by
      dsimp only
      rw [atW r,M _ _ (ord r).1,M _ _ (ord r).2]
      exact (local_iff g s _ _ _ (ord r).1 (ord r).2).symm
    constructor
    · rintro ⟨p,rfl⟩ r
      exact (link r).mpr ⟨p,rfl,rfl,rfl⟩
    · intro H
      apply (patterns_iff_triples (by decide) g s).mpr
      intro i j k ij jk
      obtain ⟨r,hr⟩ := every i j k ij jk
      have h := (link r).mp (H r)
      simpa only [hr] using h

end LeapsInBounds.Proofs.AffineLineFiveAll
