module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Packing ten truth values in a bounded integer -/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineSimple

def fromMask (n : ℕ) (i : Fin 10) : Bool := n.testBit i.val

def pack (a b c d e f g h i j : Bool) : ℕ :=
  1*a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat+64*g.toNat+128*h.toNat+256*i.toNat+512*j.toNat

theorem reconstruct (a b c d e f g h i j : Bool) :
    ∀ q, fromMask (pack a b c d e f g h i j) q = (![a,b,c,d,e,f,g,h,i,j] : Fin 10 → Bool) q := by
  revert a b c d e f g h i j
  decide +kernel

theorem pack_lt (a b c d e f g h i j : Bool) : pack a b c d e f g h i j < 1024 := by
  revert a b c d e f g h i j
  decide +kernel

def encode (w : Fin 10 → Bool) : Fin 1024 :=
  ⟨pack (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9),pack_lt _ _ _ _ _ _ _ _ _ _⟩

theorem decode_encode (w : Fin 10 → Bool) : fromMask (encode w).val = w := by
  refine (funext (reconstruct (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9))).trans ?_
  funext i
  fin_cases i <;> rfl

end LeapsInBounds.Proofs.AffineSimple
