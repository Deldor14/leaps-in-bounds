module

public import LeapsInBounds.Proofs.AffineLineFiveAll.Data
import Mathlib.Tactic

/-! # Signed relabelings of the six possible three-line patterns

The table encodes the 27 input sign triples as bits. Each entry is
checked directly against the sign predicate in Lean. Comparing ten
entries then verifies a signed relabeling on all five lines. -/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineLineFiveAll

open AffineSimple

def vertex (t : T) : Fin 3 → Fin 5 := ![t.1,t.2.1,t.2.2]

def kind (c : Code) (r : Fin 10) : Fin 6 :=
  let t:=ts r
  if par c.1 t.1 t.2.1 then (if par c.1 t.2.1 t.2.2 then 0 else 1)
  else if par c.1 t.2.1 t.2.2 then 2
  else match atSign c.2 r.val with | .neg => 3 | .zero => 4 | .pos => 5

def test (k : Fin 6) (a b c : S) : Prop :=
  match k.val with
  | 0 => pairOK a b ∧ pairOK b c
  | 1 => pairOK a b
  | 2 => pairOK b c
  | 3 => b= -1 ∨ a=1 ∨ c=1
  | 4 => zeroOK ![-a,b,-c]
  | _ => b=1 ∨ a= -1 ∨ c= -1

instance (k : Fin 6) (a b c : S) : Decidable (test k a b c) := by
  unfold test; split <;> (try dsimp only [pairOK,zeroOK]) <;> infer_instance

private theorem test_iff (c : Code) (r : Fin 10) (s : Signs 5) :
    (let t:=ts r; localOK (par c.1 t.1 t.2.1) (par c.1 t.2.1 t.2.2) (atSign c.2 r.val)
      (s t.1) (s t.2.1) (s t.2.2)) ↔
    test (kind c r) (s (vertex (ts r) 0)) (s (vertex (ts r) 1)) (s (vertex (ts r) 2)) := by
  have finite : ∀ (x y : Bool) (d a b c : S), localOK x y d a b c ↔
      test (if x then (if y then 0 else 1) else if y then 2 else
        match d with | .neg => 3 | .zero => 4 | .pos => 5) a b c := by
    intro x y d a b c;cases x <;> cases y <;> cases d <;> simp [localOK,test]
  exact finite _ _ _ _ _ _

def perm3 : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

def polarity : Fin 8 → Fin 3 → S :=
  ![![1,1,1],![-1,1,1],![1,-1,1],![-1,-1,1],![1,1,-1],![-1,1,-1],![1,-1,-1],![-1,-1,-1]]

def truth : Fin 6 → Fin 6 → Fin 8 → Nat :=
  ![![![119800321,263113,20742208,16810063,126879748,1051108,77463808,67240231],![77332993,262951,20711428,1050703,126910528,16810468,119931136,67240393],![117473353,1835593,19169728,19137031,117571876,1837348,76677568,76548103],![67240393,1050703,16810468,262951,119931136,20711428,126910528,77332993],![76548103,19137031,1837348,1835593,76677568,19169728,117571876,117473353],![67240231,16810063,1051108,263113,77463808,20742208,126879748,119800321]],![![133959175,1839103,134185408,117670399,133959175,1839103,134185408,117670399],![133993033,19174399,134105380,76696063,133993033,19174399,134105380,76696063],![117670399,1839103,134185408,133959175,117670399,1839103,134185408,133959175],![120034249,20749903,127125988,77483815,120034249,20749903,127125988,77483815],![76696063,19174399,134105380,133993033,76696063,19174399,134105380,133993033],![77483815,20749903,127125988,120034249,77483815,20749903,127125988,120034249]],![![120034249,120034249,20749903,20749903,127125988,127125988,77483815,77483815],![77483815,77483815,20749903,20749903,127125988,127125988,120034249,120034249],![133993033,133993033,19174399,19174399,134105380,134105380,76696063,76696063],![76696063,76696063,19174399,19174399,134105380,134105380,133993033,133993033],![133959175,133959175,1839103,1839103,134185408,134185408,117670399,117670399],![117670399,117670399,1839103,1839103,134185408,134185408,133959175,133959175]],![![134106919,77484031,134203876,127126015,133996111,20750335,134190025,120034303],![134190025,120034303,134203876,127126015,133996111,20750335,134106919,77484031],![127126015,77484031,134203876,134106919,120034303,20750335,134190025,133996111],![134190025,133996111,134203876,134106919,120034303,20750335,127126015,77484031],![127126015,120034303,134203876,134190025,77484031,20750335,134106919,133996111],![134106919,133996111,134203876,134190025,77484031,20750335,127126015,120034303]],![![119939879,77472713,20752868,126920783,126920783,20752868,77472713,119939879],![77472713,119939879,20752868,126920783,126920783,20752868,119939879,77472713],![126920783,77472713,20752868,119939879,119939879,20752868,77472713,126920783],![77472713,126920783,20752868,119939879,119939879,20752868,126920783,77472713],![126920783,119939879,20752868,77472713,77472713,20752868,119939879,126920783],![119939879,126920783,20752868,77472713,77472713,20752868,126920783,119939879]],![![120034303,134190025,20750335,133996111,127126015,134203876,77484031,134106919],![77484031,134106919,20750335,133996111,127126015,134203876,120034303,134190025],![133996111,134190025,20750335,120034303,134106919,134203876,77484031,127126015],![77484031,127126015,20750335,120034303,134106919,134203876,133996111,134190025],![133996111,134106919,20750335,77484031,134190025,134203876,120034303,127126015],![120034303,127126015,20750335,77484031,134190025,134203876,133996111,134106919]]]

private def digit : S → Nat | .neg => 0 | .zero => 1 | .pos => 2

private def position (a b c : S) : Nat := 9*digit a+3*digit b+digit c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem truth_spec : ∀ (k p : Fin 6) (e : Fin 8) (a b c : S),
    (truth k p e).testBit (position a b c)=true ↔
      let s : Fin 3 → S := ![a,b,c]
      test k (polarity e 0*s (perm3 p 0)) (polarity e 1*s (perm3 p 1)) (polarity e 2*s (perm3 p 2)) := by
  decide +kernel

structure Frame where
  row : Fin 10
  loc : Fin 6
  neg : Fin 8

structure Action where
  perm : Fin 5 → Fin 5
  signs : Signs 5
  frame : Fin 10 → Frame

def Good (f : Action) : Prop :=
  Function.Bijective f.perm ∧ (∀ i,f.signs i≠0) ∧ Function.Surjective (fun r => (f.frame r).row) ∧
  ∀ r j, f.perm (vertex (ts r) j)=vertex (ts (f.frame r).row) (perm3 (f.frame r).loc j) ∧
    f.signs (vertex (ts r) j)=polarity (f.frame r).neg j

instance (f : Action) : Decidable (Good f) := by
  unfold Good Function.Bijective Function.Injective Function.Surjective;infer_instance

def checksAction (u v : Code) (f : Action) : Bool := decide (∀ r : Fin 10,
  truth (kind v r) (f.frame r).loc (f.frame r).neg = truth (kind u (f.frame r).row) 0 0)

private theorem inverse (a b : S) (h : a≠0) : a*(a*b)=b := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

theorem rel_of_matches (u v : Code) (f : Action) (good : Good f) (h : checksAction u v f=true) :
    AffineSimple.Rel {s | AffineLineFiveAll.accepts u s} {s | AffineLineFiveAll.accepts v s} := by
  obtain ⟨bij,nonzero,surj,frame⟩ := good
  let π := Equiv.ofBijective f.perm bij
  have H := of_decide_eq_true h
  have step (s : Signs 5) (r : Fin 10) :
      test (kind v r) (transform π f.signs s (vertex (ts r) 0))
        (transform π f.signs s (vertex (ts r) 1)) (transform π f.signs s (vertex (ts r) 2)) ↔
      test (kind u (f.frame r).row) (s (vertex (ts (f.frame r).row) 0))
        (s (vertex (ts (f.frame r).row) 1)) (s (vertex (ts (f.frame r).row) 2)) := by
    let a (j : Fin 3) := s (vertex (ts (f.frame r).row) j)
    have eta : ![a 0,a 1,a 2]=a := by funext j;fin_cases j <;> rfl
    have V := truth_spec (kind v r) (f.frame r).loc (f.frame r).neg (a 0) (a 1) (a 2)
    have U := truth_spec (kind u (f.frame r).row) 0 0 (a 0) (a 1) (a 2)
    rw [H r] at V
    have eq := V.symm.trans U
    dsimp only at eq
    rw [eta] at eq
    have W (j) : transform π f.signs s (vertex (ts r) j)=
        polarity (f.frame r).neg j * a (perm3 (f.frame r).loc j) := by
      change f.signs _ * s (f.perm _) = _
      rw [(frame r j).1,(frame r j).2]
    simpa only [W,show polarity 0 0=1 from rfl,show polarity 0 1=1 from rfl,
      show polarity 0 2=1 from rfl,one_mul,show perm3 0 0=0 from rfl,
      show perm3 0 1=1 from rfl,show perm3 0 2=2 from rfl,a] using eq
  have equiv (s) : AffineLineFiveAll.accepts v (transform π f.signs s) ↔ AffineLineFiveAll.accepts u s := by
    constructor
    · intro A j
      obtain ⟨r,rr⟩ := surj j
      exact (test_iff u j s).mpr (rr ▸ (step s r).mp ((test_iff v r _).mp (A r)))
    · intro A r
      exact (test_iff v r _).mpr ((step s r).mpr ((test_iff u _ _).mp (A _)))
  refine ⟨π,f.signs,nonzero,Set.ext fun s => ?_⟩
  constructor
  · intro hs
    let a (i) := f.signs (π.symm i)*s (π.symm i)
    have right : transform π f.signs a=s := by
      funext i; simp [transform,a,inverse,nonzero]
    exact ⟨a,(equiv a).mp (right ▸ hs),right⟩
  · rintro ⟨a,ha,rfl⟩; exact (equiv a).mpr ha

end LeapsInBounds.Proofs.AffineLineFiveAll
