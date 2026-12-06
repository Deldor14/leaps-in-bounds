/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
The table certificate and its soundness proof are due to ldy985 (Left to Solve PR 134).
The execution model follows the Formal Conjectures Authors (2025).
Adapted to the Leaps in Bounds toolchain and namespace. These portions are licensed
under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Logic.Function.Iterate

/-!
# Two-state Busy Beaver table certificate

This is the finite table certificate of ldy985 and its soundness proof, through the
original lemma `key`. The two-sided tape is Mathlib's `Turing.Tape`. A transition
into the halt state produces a final configuration before execution returns `none`.

Source: https://github.com/lefttosolve2/open-math-agents/blob/ec74f0bb37fa6b3f23ec53a12621a5bddfbf9d7c/proofs/BusyBeaver.BB_2.lean
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BusyBeaver2Table
open Turing

structure Stmt (Γ : Type) where
  symbol : Γ
  dir : Dir

abbrev Machine (Γ Λ : Type) := Λ → Γ → Option (Option Λ × Stmt Γ)

structure Cfg (Γ Λ : Type) [Inhabited Γ] where
  q : Option Λ
  tape : Tape Γ

namespace Machine
variable {Γ Λ : Type} [Inhabited Γ]

def step (M : Machine Γ Λ) : Cfg Γ Λ → Option (Cfg Γ Λ)
  | ⟨none, _⟩ => none
  | ⟨some q, t⟩ => (M q t.head).map fun (next, act) =>
    ⟨next, (t.write act.symbol).move act.dir⟩

def init [Inhabited Λ] (l : List Γ) : Cfg Γ Λ := ⟨some default, Tape.mk₁ l⟩

def multiStep (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) : Option (Cfg Γ Λ) :=
  (Option.bind · (step M))^[n] (some c)

theorem multiStep_succ (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) :
    multiStep M c (n + 1) = (multiStep M c n).bind (step M) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

end Machine



abbrev Code := Option (Option Bool × Bool × Bool)

def dirOf (b : Bool) : Dir := match b with
  | true => Dir.right
  | false => Dir.left

def dirCode (d : Dir) : Bool := match d with
  | Dir.right => true
  | Dir.left => false

def dec (e : Code) : Option (Option Bool × Stmt Bool) :=
  e.map fun x => (x.1, ⟨x.2.1, dirOf x.2.2⟩)

def enc (x : Option (Option Bool × Stmt Bool)) : Code :=
  x.map fun p => (p.1, p.2.symbol, dirCode p.2.dir)

lemma dec_enc (x : Option (Option Bool × Stmt Bool)) : dec (enc x) = x := by
  rcases x with _ | ⟨q, ⟨a, d⟩⟩
  · rfl
  · cases d <;> rfl

abbrev Table := Code × Code × Code × Code

def entry (e : Table) (q a : Bool) : Code := match q, a with
  | false, false => e.1
  | false, true => e.2.1
  | true, false => e.2.2.1
  | true, true => e.2.2.2

def mkM (e : Table) : Machine Bool Bool := fun q a => dec (entry e q a)

def tableOf (M : Machine Bool Bool) : Table :=
  (enc (M false false), enc (M false true), enc (M true false), enc (M true true))

lemma mkM_tableOf (M : Machine Bool Bool) : mkM (tableOf M) = M := by
  funext q a
  cases q <;> cases a <;> simp [mkM, tableOf, entry, dec_enc]

def init0 : Cfg Bool Bool := Machine.init []

/-! ### Abstract interpretation -/

/-- `none`: nothing known. `some (b, tb)`: the first cell is `b`, and if `tb` the rest is blank. -/
abbrev Side := Option (Bool × Bool)

abbrev ACfg := Bool × Side × Bool × Side

def emp : ListBlank Bool := ListBlank.mk []

def gam (s : Side) (l : ListBlank Bool) : Prop := match s with
  | none => True
  | some (b, tb) => l.head = b ∧ (tb = true → l.tail = emp)

def blankSide : Side := some (false, true)

def push (w : Bool) (s : Side) : Side := some (w, s == blankSide)

def pop (s : Side) : List (Bool × Side) := match s with
  | none => [(false, none), (true, none)]
  | some (b, true) => [(b, blankSide)]
  | some (b, false) => [(b, none)]

lemma emp_head : emp.head = false := rfl

lemma emp_tail : emp.tail = emp := rfl

lemma eq_emp_of (l : ListBlank Bool) (h1 : l.head = false) (h2 : l.tail = emp) : l = emp := by
  have h := ListBlank.cons_head_tail l
  have h' := ListBlank.cons_head_tail emp
  rw [h1, h2] at h
  rw [emp_head, emp_tail] at h'
  rw [← h, h']

lemma gam_blank (l : ListBlank Bool) : gam blankSide l ↔ l = emp := by
  constructor
  · intro h
    exact eq_emp_of l h.1 (h.2 rfl)
  · intro h
    subst h
    exact ⟨emp_head, fun _ => emp_tail⟩

lemma gam_push (w : Bool) (s : Side) (l : ListBlank Bool) (h : gam s l) :
    gam (push w s) (l.cons w) := by
  refine ⟨ListBlank.head_cons w l, fun hb => ?_⟩
  rw [ListBlank.tail_cons]
  have hs : s = blankSide := by simpa using hb
  subst hs
  exact (gam_blank l).1 h

lemma gam_pop (s : Side) (l : ListBlank Bool) (h : gam s l) :
    ∃ p ∈ pop s, l.head = p.1 ∧ gam p.2 l.tail := by
  rcases s with _ | ⟨b, tb⟩
  · cases hh : l.head
    · exact ⟨(false, none), by simp [pop], rfl, trivial⟩
    · exact ⟨(true, none), by simp [pop], rfl, trivial⟩
  · cases tb
    · exact ⟨(b, none), by simp [pop], h.1, trivial⟩
    · refine ⟨(b, blankSide), by simp [pop], h.1, ?_⟩
      exact (gam_blank _).2 (h.2 rfl)

def astep (e : Table) (c : ACfg) : Option (List ACfg) :=
  match entry e c.1 c.2.2.1 with
  | none => none
  | some (none, _, _) => none
  | some (some q', w, true) => some ((pop c.2.2.2).map fun p => (q', push w c.2.1, p.1, p.2))
  | some (some q', w, false) => some ((pop c.2.1).map fun p => (q', p.2, p.1, push w c.2.2.2))

def gamC (a : ACfg) (c : Cfg Bool Bool) : Prop :=
  c.q = some a.1 ∧ gam a.2.1 c.tape.left ∧ c.tape.head = a.2.2.1 ∧ gam a.2.2.2 c.tape.right

lemma astep_sound (e : Table) (a : ACfg) (c : Cfg Bool Bool) (h : gamC a c) (ss : List ACfg)
    (hs : astep e a = some ss) :
    ∃ c', Machine.step (mkM e) c = some c' ∧ ∃ a' ∈ ss, gamC a' c' := by
  obtain ⟨q, L, hd, R⟩ := a
  obtain ⟨cq, ⟨th, tl, tr⟩⟩ := c
  obtain ⟨hq, hL, hh, hR⟩ := h
  simp only at hq hL hh hR
  subst hq
  subst hh
  unfold astep at hs
  simp only at hs
  rcases he : entry e q th with _ | ⟨q', w, d⟩
  · rw [he] at hs
    simp at hs
  · rw [he] at hs
    rcases q' with _ | q'
    · simp at hs
    · cases d
      · simp only [Option.some.injEq] at hs
        subst hs
        obtain ⟨p, hp, hp1, hp2⟩ := gam_pop L tl hL
        refine ⟨⟨some q', ⟨tl.head, tl.tail, tr.cons w⟩⟩, ?_, (q', p.2, p.1, push w R), ?_, ?_⟩
        · simp [Machine.step, mkM, he, dec, dirOf, Tape.write, Tape.move]
        · exact List.mem_map.2 ⟨p, hp, rfl⟩
        · exact ⟨rfl, hp2, hp1, gam_push w R tr hR⟩
      · simp only [Option.some.injEq] at hs
        subst hs
        obtain ⟨p, hp, hp1, hp2⟩ := gam_pop R tr hR
        refine ⟨⟨some q', ⟨tr.head, tl.cons w, tr.tail⟩⟩, ?_, (q', push w L, p.1, p.2), ?_, ?_⟩
        · simp [Machine.step, mkM, he, dec, dirOf, Tape.write, Tape.move]
        · exact List.mem_map.2 ⟨p, hp, rfl⟩
        · exact ⟨rfl, gam_push w L tl hL, hp1, hp2⟩

def a0 : ACfg := (false, blankSide, false, blankSide)

lemma gamC_init : gamC a0 init0 :=
  ⟨rfl, (gam_blank _).2 rfl, rfl, (gam_blank _).2 rfl⟩

/-- Untrusted search for a closed set of abstract configurations. -/
def bfs (e : Table) : Nat → List ACfg → List ACfg → List ACfg
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, c :: todo, seen =>
    match astep e c with
    | none => seen
    | some ss =>
      let new := ss.filter fun x => !(seen.contains x)
      bfs e n (new ++ todo) (new ++ seen)

/-- Trusted check that a set of abstract configurations is closed and never halts. -/
def check (e : Table) (S : List ACfg) : Bool :=
  S.contains a0 && S.all fun c =>
    match astep e c with
    | none => false
    | some ss => ss.all fun x => S.contains x

lemma check_sound (e : Table) (S : List ACfg) (h : check e S = true) (n : ℕ) :
    ∃ c a, Machine.multiStep (mkM e) init0 n = some c ∧ a ∈ S ∧ gamC a c := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨h0, hS⟩ := h
  induction n with
  | zero => exact ⟨init0, a0, rfl, h0, gamC_init⟩
  | succ n ih =>
    obtain ⟨c, a, hc, ha, hg⟩ := ih
    have hSa := hS a ha
    rcases hst : astep e a with _ | ss
    · rw [hst] at hSa
      simp at hSa
    · rw [hst] at hSa
      obtain ⟨c', hc', a', ha', hg'⟩ := astep_sound e a c hg ss hst
      refine ⟨c', a', ?_, ?_, hg'⟩
      · rw [Machine.multiStep_succ, hc]
        exact hc'
      · have := List.all_eq_true.1 hSa a' ha'
        simpa using this

def halts7 (e : Table) : Bool := (Machine.multiStep (mkM e) init0 7).isNone

def ok (e : Table) : Bool := halts7 e || check e (bfs e 40 [a0] [a0])

def allE : List Code :=
  none :: ([none, some false, some true].flatMap fun q =>
    [false, true].flatMap fun w => [false, true].map fun d => some (q, w, d))

lemma mem_allE (e : Code) : e ∈ allE := by
  rcases e with _ | ⟨q, w, d⟩
  · simp [allE]
  · rcases q with _ | q <;> [skip; cases q] <;> cases w <;> cases d <;> simp [allE]

def bigCheck : Bool :=
  allE.all fun e1 => allE.all fun e2 => allE.all fun e3 => allE.all fun e4 => ok (e1, e2, e3, e4)

set_option maxRecDepth 100000 in
lemma bigCheck_true : bigCheck = true := by decide +kernel

lemma ok_all (e : Table) : ok e = true := by
  have h := bigCheck_true
  simp only [bigCheck, List.all_eq_true] at h
  exact h e.1 (mem_allE _) e.2.1 (mem_allE _) e.2.2.1 (mem_allE _) e.2.2.2 (mem_allE _)

/-- A two-state, two-symbol machine on `Bool` that ever halts, halts within 7 steps. -/
lemma key (M : Machine Bool Bool) (n : ℕ) (h : Machine.multiStep M init0 (n + 1) = none) :
    Machine.multiStep M init0 7 = none := by
  rw [← mkM_tableOf M] at h ⊢
  have hok := ok_all (tableOf M)
  simp only [ok, Bool.or_eq_true] at hok
  rcases hok with h7 | hc
  · simpa [halts7] using h7
  · obtain ⟨c, a, hc', -, -⟩ := check_sound _ _ hc (n + 1)
    rw [h] at hc'
    simp at hc'


end LeapsInBounds.Proofs.BusyBeaver2Table
