module

public import LeapsInBounds.Proofs.AffineGeneralSeven.Enumeration
public import LeapsInBounds.Proofs.AffineGeneralSeven.Bitplanes
import Mathlib.Tactic

/-! # The extensions of a fixed six-line word

For each old triple, the four-label packet asks that three new bits be
nondecreasing or nonincreasing according to the old sign. The columns of
the fifteen-variable Boolean truth table let us intersect all twenty
constraints using integer bit operations. -/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineGeneralSeven

structure Sector where
  old : Fin 20
  b : Fin 15
  c : Fin 15
  d : Fin 15
deriving Inhabited

def Sector.packet (p : Sector) : Four :=
  ⟨⟨p.old,by omega⟩,⟨20+p.b.val,by omega⟩,⟨20+p.c.val,by omega⟩,⟨20+p.d.val,by omega⟩⟩

def sectors : List Sector :=
  [⟨0,0,1,5⟩, ⟨1,0,2,6⟩, ⟨4,0,3,7⟩, ⟨10,0,4,8⟩, ⟨2,1,2,9⟩, ⟨5,1,3,10⟩, ⟨11,1,4,11⟩, ⟨6,2,3,12⟩, ⟨12,2,4,13⟩, ⟨13,3,4,14⟩, ⟨3,5,6,9⟩, ⟨7,5,7,10⟩, ⟨14,5,8,11⟩, ⟨8,6,7,12⟩, ⟨15,6,8,13⟩, ⟨16,7,8,14⟩, ⟨9,9,10,12⟩, ⟨17,9,11,13⟩, ⟨18,10,11,14⟩, ⟨19,12,13,14⟩]

private theorem geometric : sectors.all (fun s => coherent s.packet) = true := by decide +kernel

def full : Nat := 2^(2^15)-1

def incMask (b c d : Nat) : Nat :=
  full ^^^ ((b ^^^ (b &&& c)) ||| (c ^^^ (c &&& d)))

def sectorMask (p : Sector) (base : Nat) : Nat :=
  let b := plane 15 p.b
  let c := plane 15 p.c
  let d := plane 15 p.d
  if base.testBit p.old then incMask d c b else incMask b c d

def allowed (base : Nat) : Nat :=
  sectors.foldr (fun p t => sectorMask p base &&& t) full

local instance (a b c d : Bool) : Decidable (AffineSimple.steps a b c d) := by unfold AffineSimple.steps; infer_instance

private theorem inc_read (s b c d : Nat) (hs : s<2^15) :
    (incMask b c d).testBit s = decide (b.testBit s ≤ c.testBit s ∧ c.testBit s ≤ d.testBit s) := by
  simp only [incMask,full,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    hs,decide_true]
  cases b.testBit s <;> cases c.testBit s <;> cases d.testBit s <;> decide

private theorem sector_read (p : Sector) (g : G) (mono : StrictMono (AffineSimple.X g))
    (ok : coherent p.packet = true) :
    (sectorMask p (encode (word g)%2^20)).testBit ((encode (word g) >>> 20)%2^15) = true := by
  let z := encode (word g)
  let s := (z >>> 20)%2^15
  have hs : s<2^15 := Nat.mod_lt _ (by decide)
  have old : (z%2^20).testBit p.old = z.testBit p.old := by
    rw [Nat.testBit_mod_two_pow]; simp only [p.old.isLt,decide_true,Bool.true_and]
  have newBit (r : Fin 15) : (plane 15 r).testBit s = z.testBit (20+r.val) := by
    rw [plane_read]
    simp only [hs,decide_true,Bool.true_and,s,Nat.testBit_mod_two_pow,r.isLt,Nat.testBit_shiftRight]
  have h := geometric_packet g mono p.packet ok
  unfold fits at h
  change decide (AffineSimple.steps (z.testBit p.old) (z.testBit (20+p.b.val))
    (z.testBit (20+p.c.val)) (z.testBit (20+p.d.val))) = true at h
  change (sectorMask p (z%2^20)).testBit s = true
  simp only [sectorMask,old]
  split <;> rename_i eqb <;> simp only [inc_read _ _ _ _ hs,newBit]
  all_goals
    cases hb : z.testBit (20+p.b.val) <;> cases hc : z.testBit (20+p.c.val) <;>
      cases hd : z.testBit (20+p.d.val) <;> simp_all [AffineSimple.steps]

theorem allowed_word (g : G) (mono : StrictMono (AffineSimple.X g)) :
    (allowed (encode (word g)%2^20)).testBit ((encode (word g) >>> 20)%2^15) = true := by
  let z := encode (word g)
  have ok (ps : List Sector) (h : ∀ p ∈ ps,coherent p.packet = true) :
      (ps.foldr (fun p t => sectorMask p (z%2^20) &&& t) full).testBit ((z >>> 20)%2^15) = true := by
    induction ps with
    | nil =>
      change (2^(2^15)-1).testBit _ = true
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact Nat.mod_lt _ (by decide)
    | cons p ps ih =>
      rw [List.foldr_cons,Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨sector_read p g mono (h _ (by simp)),ih (fun q hq => h q (by simp [hq]))⟩
  exact ok sectors (List.all_eq_true.mp geometric)

end LeapsInBounds.Proofs.AffineGeneralSeven
