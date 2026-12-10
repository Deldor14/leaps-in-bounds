module

public import LeapsInBounds.Proofs.AffineSimple.Relabel
import Mathlib.Tactic

/-! # Packet tests for the 35 triple signs of seven affine lines -/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineGeneralSeven

open AffineSimple

abbrev Word := Fin 35 → Bool
abbrev G := AffineLineSweep.Graphs 7

def triples : Fin 35 → Triple 7 :=
  ![(0,1,2),(0,1,3),(0,2,3),(1,2,3),(0,1,4),(0,2,4),(0,3,4),(1,2,4),(1,3,4),(2,3,4),(0,1,5),(0,2,5),(0,3,5),(0,4,5),(1,2,5),(1,3,5),(1,4,5),(2,3,5),(2,4,5),(3,4,5),(0,1,6),(0,2,6),(0,3,6),(0,4,6),(0,5,6),(1,2,6),(1,3,6),(1,4,6),(1,5,6),(2,3,6),(2,4,6),(2,5,6),(3,4,6),(3,5,6),(4,5,6)]

abbrev accepts := AffineSimple.accepts triples
noncomputable abbrev word := AffineSimple.word triples

theorem word_patterns (g : G) (mono : StrictMono (X g))
    (nz : ∀ i j k,i<j → j<k → offset g i j k≠0) :
    g.patterns = {s | accepts (word g) s} :=
  AffineSimple.word_patterns triples (by decide) (by decide) (by decide) g mono nz

def decode (m : Nat) (i : Fin 35) := m.testBit i.val

def encode (w : Word) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

theorem decode_encode (w : Word) : decode (encode w) = w := by
  funext i
  unfold decode encode
  rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp only [i.isLt, dif_pos, Option.getD_some]

local instance (a b c d : Bool) : Decidable (steps a b c d) := by unfold steps; infer_instance

def fits (m a b c d : Nat) := decide (steps (m.testBit a) (m.testBit b)
  (m.testBit c) (m.testBit d))

private theorem fits_mod (m k a b c d : Nat) (ha : a<k) (hb : b<k) (hc : c<k) (hd : d<k) :
    fits (m%2^k) a b c d = fits m a b c d := by
  simp [fits,Nat.testBit_mod_two_pow,ha,hb,hc,hd]

/-- At step i, test the packets whose last available bit is i. -/
def stage : Nat → Nat → Bool
  | 3,m => fits m 0 1 2 3
  | 7,m => fits m 0 4 5 7
  | 8,m => fits m 1 4 6 8
  | 9,m => fits m 2 5 6 9 && fits m 3 7 8 9
  | 14,m => fits m 0 10 11 14
  | 15,m => fits m 1 10 12 15
  | 16,m => fits m 4 10 13 16
  | 17,m => fits m 2 11 12 17 && fits m 3 14 15 17
  | 18,m => fits m 5 11 13 18 && fits m 7 14 16 18
  | 19,m => fits m 6 12 13 19 && fits m 8 15 16 19 && fits m 9 17 18 19
  | _,_ => true

structure Four where
  a : Fin 35
  b : Fin 35
  c : Fin 35
  d : Fin 35
deriving DecidableEq, Inhabited

def coherent (p : Four) : Bool :=
  let (i,j,k) := triples p.a
  let l := (triples p.d).2.2
  decide (i<j ∧ j<k ∧ k<l ∧ triples p.b=(i,j,l) ∧
    triples p.c=(i,k,l) ∧ triples p.d=(j,k,l))

theorem geometric_packet (g : G) (mono : StrictMono (X g)) (p : Four)
    (hp : coherent p = true) :
    fits (encode (word g)) p.a p.b p.c p.d = true := by
  obtain ⟨i,j,k,ht⟩ : ∃ i j k,triples p.a=(i,j,k) := ⟨_,_,_,rfl⟩
  obtain ⟨u,v,l,hD⟩ : ∃ u v l,triples p.d=(u,v,l) := ⟨_,_,_,rfl⟩
  simp only [coherent,ht,hD,decide_eq_true_eq] at hp
  obtain ⟨ij,jk,kl,hb,hc,hd⟩ := hp
  apply decide_eq_true
  change steps (decode _ p.a) (decode _ p.b) (decode _ p.c) (decode _ p.d)
  simp only [decode_encode,word,AffineSimple.word,ht,hb,hc,hD,hd]
  exact packet g mono i j k l ij jk kl

private theorem prefix_packet (g : G) (mono : StrictMono (X g)) (t : Nat)
    (a b c d : Fin 35) (hc : coherent ⟨a,b,c,d⟩ = true)
    (hh : a.val<t ∧ b.val<t ∧ c.val<t ∧ d.val<t) :
    fits (encode (word g)%2^t) a b c d = true :=
  (fits_mod _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).trans
    (geometric_packet g mono ⟨a,b,c,d⟩ hc)

theorem word_stages (g : G) (mono : StrictMono (X g)) (i : Fin 20) :
    stage i.val ((encode (word g)) % 2^(i.val+1)) = true := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact prefix_packet g mono 4 0 1 2 3 (by decide) (by decide)
  · rfl
  · rfl
  · rfl
  · exact prefix_packet g mono 8 0 4 5 7 (by decide) (by decide)
  · exact prefix_packet g mono 9 1 4 6 8 (by decide) (by decide)
  · exact Bool.and_eq_true_iff.mpr ⟨prefix_packet g mono 10 2 5 6 9 (by decide) (by decide), prefix_packet g mono 10 3 7 8 9 (by decide) (by decide)⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_packet g mono 15 0 10 11 14 (by decide) (by decide)
  · exact prefix_packet g mono 16 1 10 12 15 (by decide) (by decide)
  · exact prefix_packet g mono 17 4 10 13 16 (by decide) (by decide)
  · exact Bool.and_eq_true_iff.mpr ⟨prefix_packet g mono 18 2 11 12 17 (by decide) (by decide), prefix_packet g mono 18 3 14 15 17 (by decide) (by decide)⟩
  · exact Bool.and_eq_true_iff.mpr ⟨prefix_packet g mono 19 5 11 13 18 (by decide) (by decide), prefix_packet g mono 19 7 14 16 18 (by decide) (by decide)⟩
  · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨prefix_packet g mono 20 6 12 13 19 (by decide) (by decide), prefix_packet g mono 20 8 15 16 19 (by decide) (by decide)⟩, prefix_packet g mono 20 9 17 18 19 (by decide) (by decide)⟩

end LeapsInBounds.Proofs.AffineGeneralSeven
