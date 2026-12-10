module

public import LeapsInBounds.Proofs.AffineGeneralSix.Words
public import LeapsInBounds.Proofs.AffineSimple.Bits
import Mathlib.Tactic

/-! # Signed dihedral relabelings of six directions

A cyclic shift or reversal of the six labels changes the middle position
in some triples. With the appropriate side changes, every transformed
system again has the form of a triple sign word. The coefficient check
below is uniform in the input word.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineGeneralSix

open AffineSimple
abbrev Half := Fin 1024
abbrev Pair := Half × Half

def pairWord (x : Pair) (r : Fin 20) : Bool :=
  if h : r.val<10 then fromMask x.1.val ⟨r.val,h⟩
  else fromMask x.2.val ⟨r.val-10,by omega⟩

theorem pair_surj (w : Word) : ∃ t,pairWord t=w := by
  let lo (i : Fin 10) := w ⟨i.val,by omega⟩
  let hi (i : Fin 10) := w ⟨i.val+10,by omega⟩
  refine ⟨(encode lo,encode hi),?_⟩
  funext i
  simp only [pairWord,decode_encode]
  fin_cases i <;> rfl

private def perm : Fin 24 → Fin 6 → Fin 6 :=
  ![![0,1,2,3,4,5],
   ![0,1,2,3,4,5],
   ![1,2,3,4,5,0],
   ![1,2,3,4,5,0],
   ![2,3,4,5,0,1],
   ![2,3,4,5,0,1],
   ![3,4,5,0,1,2],
   ![3,4,5,0,1,2],
   ![4,5,0,1,2,3],
   ![4,5,0,1,2,3],
   ![5,0,1,2,3,4],
   ![5,0,1,2,3,4],
   ![0,5,4,3,2,1],
   ![0,5,4,3,2,1],
   ![1,0,5,4,3,2],
   ![1,0,5,4,3,2],
   ![2,1,0,5,4,3],
   ![2,1,0,5,4,3],
   ![3,2,1,0,5,4],
   ![3,2,1,0,5,4],
   ![4,3,2,1,0,5],
   ![4,3,2,1,0,5],
   ![5,4,3,2,1,0],
   ![5,4,3,2,1,0]]

def clauses : Fin 24 → Fin 20 → Fin 20 :=
  ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
   ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
   ![6,7,14,8,15,16,9,17,18,19,0,1,2,10,3,4,11,5,12,13],
   ![6,7,14,8,15,16,9,17,18,19,0,1,2,10,3,4,11,5,12,13],
   ![9,17,3,18,4,11,19,5,12,13,6,7,14,0,8,15,1,16,2,10],
   ![9,17,3,18,4,11,19,5,12,13,6,7,14,0,8,15,1,16,2,10],
   ![19,5,8,12,15,1,13,16,2,10,9,17,3,6,18,4,7,11,14,0],
   ![19,5,8,12,15,1,13,16,2,10,9,17,3,6,18,4,7,11,14,0],
   ![13,16,18,2,4,7,10,11,14,0,19,5,8,9,12,15,17,1,3,6],
   ![13,16,18,2,4,7,10,11,14,0,19,5,8,9,12,15,17,1,3,6],
   ![10,11,12,14,15,17,0,1,3,6,13,16,18,19,2,4,5,7,8,9],
   ![10,11,12,14,15,17,0,1,3,6,13,16,18,19,2,4,5,7,8,9],
   ![13,12,11,5,4,3,19,18,17,9,10,2,1,0,16,15,14,8,7,6],
   ![13,12,11,5,4,3,19,18,17,9,10,2,1,0,16,15,14,8,7,6],
   ![10,2,1,16,15,8,13,12,5,19,0,14,7,6,11,4,3,18,17,9],
   ![10,2,1,16,15,8,13,12,5,19,0,14,7,6,11,4,3,18,17,9],
   ![0,14,7,11,4,18,10,2,16,13,6,3,17,9,1,15,8,12,5,19],
   ![0,14,7,11,4,18,10,2,16,13,6,3,17,9,1,15,8,12,5,19],
   ![6,3,17,1,15,12,0,14,11,10,9,8,5,19,7,4,18,2,16,13],
   ![6,3,17,1,15,12,0,14,11,10,9,8,5,19,7,4,18,2,16,13],
   ![9,8,5,7,4,2,6,3,1,0,19,18,16,13,17,15,12,14,11,10],
   ![9,8,5,7,4,2,6,3,1,0,19,18,16,13,17,15,12,14,11,10],
   ![19,18,16,17,15,14,9,8,7,6,13,12,11,10,5,4,2,3,1,0],
   ![19,18,16,17,15,14,9,8,7,6,13,12,11,10,5,4,2,3,1,0]]

private def sides : Fin 24 → Signs :=
  ![![-1,-1,-1,-1,-1,-1],
   ![1,1,1,1,1,1],
   ![-1,-1,-1,-1,-1,1],
   ![1,1,1,1,1,-1],
   ![-1,-1,-1,-1,1,1],
   ![1,1,1,1,-1,-1],
   ![-1,-1,-1,1,1,1],
   ![1,1,1,-1,-1,-1],
   ![-1,-1,1,1,1,1],
   ![1,1,-1,-1,-1,-1],
   ![-1,1,1,1,1,1],
   ![1,-1,-1,-1,-1,-1],
   ![-1,1,1,1,1,1],
   ![1,-1,-1,-1,-1,-1],
   ![-1,-1,1,1,1,1],
   ![1,1,-1,-1,-1,-1],
   ![-1,-1,-1,1,1,1],
   ![1,1,1,-1,-1,-1],
   ![-1,-1,-1,-1,1,1],
   ![1,1,1,1,-1,-1],
   ![-1,-1,-1,-1,-1,1],
   ![1,1,1,1,1,-1],
   ![-1,-1,-1,-1,-1,-1],
   ![1,1,1,1,1,1]]

def flips : Fin 24 → Fin 20 → Bool :=
  ![![true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
   ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
   ![true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false],
   ![false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true],
   ![true,true,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true],
   ![false,false,true,false,true,true,false,true,true,true,true,true,true,false,true,true,false,true,false,false],
   ![true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,false],
   ![false,true,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,true],
   ![false,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false],
   ![true,true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,true],
   ![true,true,true,true,true,true,false,false,false,false,true,true,true,true,false,false,false,false,false,false],
   ![false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true],
   ![true,true,true,true,true,true,false,false,false,false,true,true,true,true,false,false,false,false,false,false],
   ![false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true],
   ![false,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false],
   ![true,true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,true],
   ![true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,false],
   ![false,true,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,true],
   ![true,true,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true],
   ![false,false,true,false,true,true,false,true,true,true,true,true,true,false,true,true,false,true,false,false],
   ![true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false],
   ![false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true],
   ![true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
   ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]]

def applyWord (d : Fin 24) (u : Word) (r : Fin 20) := (u (clauses d r)).xor (flips d r)

private theorem permutations : ∀ d, Function.Bijective (perm d) ∧ Function.Bijective (clauses d) := by
  have h : ∀ d,(∀ i,∃ j,perm d j=i) ∧ (∀ r,∃ j,clauses d j=r) := by decide +kernel
  intro d
  exact ⟨Finite.surjective_iff_bijective.mp (h d).1,Finite.surjective_iff_bijective.mp (h d).2⟩

private theorem coefficients : ∀ d r i (bit : Bool),
    coefficientBit (triples r) (bit.xor (flips d r)) i =
      sides d i*coefficientBit (triples (clauses d r)) bit (perm d i) := by decide +kernel

theorem apply_rel (d : Fin 24) (u : Word) :
    Rel {s | accepts u s} {s | accepts (applyWord d u) s} := by
  apply AffineSimple.recognized triples (by decide) u (applyWord d u)
    (perm d) (clauses d) (sides d) (permutations d).1 (permutations d).2
    ((by decide : ∀ d i,sides d i ≠ 0) d)
  intro r i
  exact coefficients d r i _

end LeapsInBounds.Proofs.AffineGeneralSix
