module

public import LeapsInBounds.Statements.BusyBeaver
public import LeapsInBounds.Proofs.BusyBeaver2Table
import Mathlib.Tactic.FinCases

/-!
# The two-state Busy Beaver shift upper bound

We transport the finite table certificate of ldy985 (Left to Solve PR 134) to
the integer-indexed tape. A final transition writes and moves. Its resulting
configuration is present, and the next attempted step yields no configuration.
The initial state is arbitrary. The numerical bound is due to Brady (1964).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BusyBeaver2Upper

open LeapsInBounds.BusyBeaver
open Turing

def encode (start q : Fin 2) : Bool := decide (q ≠ start)

def decode (start : Fin 2) (b : Bool) : Fin 2 :=
  if b then start + 1 else start

private theorem decode_encode (start q : Fin 2) : decode start (encode start q) = q := by
  fin_cases start <;> fin_cases q <;> decide

/-- All four entries are present, including transitions into the halt state. -/
def asTable (M : Machine 2) (start : Fin 2) : BusyBeaver2Table.Machine Bool Bool := fun q a =>
  let (w, r, next) := M.δ (decode start q) a
  some (next.map (encode start), ⟨w, BusyBeaver2Table.dirOf r⟩)

private def Related (start : Fin 2) (c : Config 2) (t : BusyBeaver2Table.Cfg Bool Bool) : Prop :=
  t.q = c.state.map (encode start) ∧ ∀ i : ℤ, t.tape.nth i = c.tape (c.head + i)

private theorem step_related {M : Machine 2} {start q : Fin 2} {c : Config 2}
    {t : BusyBeaver2Table.Cfg Bool Bool} (hr : Related start c t) (hq : c.state = some q) :
    ∃ t', BusyBeaver2Table.Machine.step (asTable M start) t = some t' ∧ Related start (M.step c) t' := by
  rcases t with ⟨ts, tape⟩
  have hs : ts = some (encode start q) := hr.1.trans (by simp [hq])
  have ht : ∀ i : ℤ, tape.nth i = c.tape (c.head + i) := hr.2
  have hh : tape.head = c.tape c.head := by simpa using ht 0
  subst ts
  rcases he : M.δ q (c.tape c.head) with ⟨w, r, next⟩
  refine ⟨⟨next.map (encode start), (tape.write w).move (BusyBeaver2Table.dirOf r)⟩, ?_, ?_⟩
  · simp [BusyBeaver2Table.Machine.step, asTable, decode_encode, hh, he]
  · have hwrite (i : ℤ) :
        (tape.write w).nth i = Function.update c.tape c.head w (c.head + i) := by
      rw [Tape.write_nth]
      by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        rw [Function.update_of_ne (by omega : c.head + i ≠ c.head)]
        exact ht i
    constructor
    · simp [Machine.step, hq, he]
    · intro i
      cases r <;> simp [Machine.step, hq, he, BusyBeaver2Table.dirOf, hwrite] <;> congr 1 <;> omega

private theorem run_succ (M : Machine 2) (q : Fin 2) (n : ℕ) :
    M.run q (n+1) = M.step (M.run q n) := by
  unfold Machine.run
  rw [Function.iterate_succ', Function.comp_apply]

private theorem related_until_halt {M : Machine 2} {start : Fin 2} {k : ℕ} (h : M.HaltsIn start k)
    (j : ℕ) (hj : j ≤ k) :
    ∃ t, BusyBeaver2Table.Machine.multiStep (asTable M start) BusyBeaver2Table.init0 j = some t ∧
      Related start (M.run start j) t := by
  induction j with
  | zero =>
    refine ⟨BusyBeaver2Table.init0, rfl, ?_, ?_⟩
    · simp [BusyBeaver2Table.init0, BusyBeaver2Table.Machine.init, Machine.run, encode]
    · intro i
      cases i with
      | ofNat a => cases a <;> rfl
      | negSucc a => rfl
  | succ j ih =>
    obtain ⟨t, ht, hr⟩ := ih (by omega)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (h.2 j (by omega))
    obtain ⟨t', hstep, hr'⟩ := step_related hr hq
    exact ⟨t', by rw [BusyBeaver2Table.Machine.multiStep_succ, ht]; exact hstep, by rwa [run_succ]⟩

/-- At the first halt, the table run still has a configuration at step `k`
and has none at `k + 1`. This holds for every table and every initial state. -/
theorem first_halt_steps {M : Machine 2} {start : Fin 2} {k : ℕ} (h : M.HaltsIn start k) :
    (∃ t, BusyBeaver2Table.Machine.multiStep (asTable M start) BusyBeaver2Table.init0 k = some t ∧ t.q = none) ∧
      BusyBeaver2Table.Machine.multiStep (asTable M start) BusyBeaver2Table.init0 (k+1) = none := by
  obtain ⟨t, ht, hr⟩ := related_until_halt h k le_rfl
  have hhalt : t.q = none := hr.1.trans (by simp [h.1])
  refine ⟨⟨t, ht, hhalt⟩, ?_⟩
  rw [BusyBeaver2Table.Machine.multiStep_succ, ht]
  rcases t with ⟨_ | q, tape⟩
  · rfl
  · contradiction

/-- Every halting two-state machine takes at most six shifts on the blank tape. -/
theorem upper : ShiftUpperBound 2 6 := by
  intro M start k h
  have h7 := BusyBeaver2Table.key (asTable M start) k (first_halt_steps h).2
  by_contra! hlarge
  obtain ⟨t, ht, _⟩ := related_until_halt h 7 (by omega)
  rw [h7] at ht
  contradiction

end LeapsInBounds.Proofs.BusyBeaver2Upper
