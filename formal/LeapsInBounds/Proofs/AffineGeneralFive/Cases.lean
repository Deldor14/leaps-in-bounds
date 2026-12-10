module

public import LeapsInBounds.Proofs.AffineGeneralFive.Relabel
import Mathlib.Tactic

/-! # The six classes of five lines in general position

Bit `i` of a mask records the sign for the `i`th triple in lexicographic
order. Exhaustion of the five four-label packets leaves 62 masks. Each
signed relabeling below is checked against its full coefficient matrix.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineGeneralFive

def fromMask (n : ℕ) (i : Fin 10) : Bool := n.testBit i.val

def representatives : Fin 6 → Word :=
  ![fromMask 0,fromMask 512,fromMask 768,fromMask 64,fromMask 192,fromMask 200]

private abbrev Classified (w : Word) :=
  ∃ k, Rel {s | accepts (representatives k) s} {s | accepts w s}

private theorem case0 : Classified (fromMask 0) :=
  ⟨0, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case512 : Classified (fromMask 512) :=
  ⟨1, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case768 : Classified (fromMask 768) :=
  ⟨2, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case896 : Classified (fromMask 896) :=
  ⟨1, recognized _ _ ![0,4,3,2,1] ![5,4,2,3,1,0,9,8,7,6] ![1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case64 : Classified (fromMask 64) :=
  ⟨3, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case192 : Classified (fromMask 192) :=
  ⟨4, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case448 : Classified (fromMask 448) :=
  ⟨3, recognized _ _ ![0,4,3,2,1] ![5,4,2,3,1,0,9,8,7,6] ![1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case960 : Classified (fromMask 960) :=
  ⟨0, recognized _ _ ![0,4,3,2,1] ![5,4,2,3,1,0,9,8,7,6] ![1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case800 : Classified (fromMask 800) :=
  ⟨1, recognized _ _ ![2,3,4,0,1] ![9,3,6,4,7,0,5,8,1,2] ![-1,-1,-1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case928 : Classified (fromMask 928) :=
  ⟨2, recognized _ _ ![2,3,4,0,1] ![9,3,6,4,7,0,5,8,1,2] ![-1,-1,-1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case992 : Classified (fromMask 992) :=
  ⟨1, recognized _ _ ![4,0,1,2,3] ![2,4,5,7,8,9,0,1,3,6] ![1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case944 : Classified (fromMask 944) :=
  ⟨1, recognized _ _ ![3,2,1,0,4] ![6,3,9,1,8,5,0,7,4,2] ![1,1,1,1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case1008 : Classified (fromMask 1008) :=
  ⟨2, recognized _ _ ![1,0,4,3,2] ![2,1,0,8,7,6,5,4,3,9] ![-1,-1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case72 : Classified (fromMask 72) :=
  ⟨4, recognized _ _ ![1,2,3,4,0] ![6,7,0,8,1,2,9,3,4,5] ![-1,-1,-1,-1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case200 : Classified (fromMask 200) :=
  ⟨5, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case456 : Classified (fromMask 456) :=
  ⟨4, recognized _ _ ![1,0,4,3,2] ![2,1,0,8,7,6,5,4,3,9] ![-1,-1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case216 : Classified (fromMask 216) :=
  ⟨4, recognized _ _ ![2,1,0,4,3] ![0,7,6,4,3,9,2,1,8,5] ![1,1,1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case472 : Classified (fromMask 472) :=
  ⟨3, recognized _ _ ![1,0,4,3,2] ![2,1,0,8,7,6,5,4,3,9] ![-1,-1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case504 : Classified (fromMask 504) :=
  ⟨0, recognized _ _ ![1,0,4,3,2] ![2,1,0,8,7,6,5,4,3,9] ![-1,-1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case1016 : Classified (fromMask 1016) :=
  ⟨1, recognized _ _ ![1,0,4,3,2] ![2,1,0,8,7,6,5,4,3,9] ![-1,-1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case948 : Classified (fromMask 948) :=
  ⟨0, recognized _ _ ![1,2,3,4,0] ![6,7,0,8,1,2,9,3,4,5] ![1,1,1,1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case1012 : Classified (fromMask 1012) :=
  ⟨1, recognized _ _ ![1,2,3,4,0] ![6,7,0,8,1,2,9,3,4,5] ![1,1,1,1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case508 : Classified (fromMask 508) :=
  ⟨1, recognized _ _ ![3,4,0,1,2] ![5,8,9,1,3,6,2,4,7,0] ![-1,-1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case1020 : Classified (fromMask 1020) :=
  ⟨2, recognized _ _ ![1,2,3,4,0] ![6,7,0,8,1,2,9,3,4,5] ![1,1,1,1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case74 : Classified (fromMask 74) :=
  ⟨3, recognized _ _ ![1,2,3,4,0] ![6,7,0,8,1,2,9,3,4,5] ![-1,-1,-1,-1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case202 : Classified (fromMask 202) :=
  ⟨4, recognized _ _ ![2,3,4,0,1] ![9,3,6,4,7,0,5,8,1,2] ![1,1,1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case218 : Classified (fromMask 218) :=
  ⟨3, recognized _ _ ![2,1,0,4,3] ![0,7,6,4,3,9,2,1,8,5] ![1,1,1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case222 : Classified (fromMask 222) :=
  ⟨0, recognized _ _ ![2,1,0,4,3] ![0,7,6,4,3,9,2,1,8,5] ![1,1,1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case254 : Classified (fromMask 254) :=
  ⟨1, recognized _ _ ![2,1,0,4,3] ![0,7,6,4,3,9,2,1,8,5] ![1,1,1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case510 : Classified (fromMask 510) :=
  ⟨2, recognized _ _ ![2,1,0,4,3] ![0,7,6,4,3,9,2,1,8,5] ![1,1,1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case1022 : Classified (fromMask 1022) :=
  ⟨1, recognized _ _ ![4,3,2,1,0] ![9,8,5,7,4,2,6,3,1,0] ![-1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case1 : Classified (fromMask 1) :=
  ⟨1, recognized _ _ ![4,3,2,1,0] ![9,8,5,7,4,2,6,3,1,0] ![1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case513 : Classified (fromMask 513) :=
  ⟨2, recognized _ _ ![2,1,0,4,3] ![0,7,6,4,3,9,2,1,8,5] ![-1,-1,-1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case769 : Classified (fromMask 769) :=
  ⟨1, recognized _ _ ![2,1,0,4,3] ![0,7,6,4,3,9,2,1,8,5] ![-1,-1,-1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case801 : Classified (fromMask 801) :=
  ⟨0, recognized _ _ ![2,1,0,4,3] ![0,7,6,4,3,9,2,1,8,5] ![-1,-1,-1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case805 : Classified (fromMask 805) :=
  ⟨3, recognized _ _ ![2,1,0,4,3] ![0,7,6,4,3,9,2,1,8,5] ![-1,-1,-1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case821 : Classified (fromMask 821) :=
  ⟨4, recognized _ _ ![2,3,4,0,1] ![9,3,6,4,7,0,5,8,1,2] ![-1,-1,-1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case949 : Classified (fromMask 949) :=
  ⟨3, recognized _ _ ![1,2,3,4,0] ![6,7,0,8,1,2,9,3,4,5] ![1,1,1,1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case3 : Classified (fromMask 3) :=
  ⟨2, recognized _ _ ![1,2,3,4,0] ![6,7,0,8,1,2,9,3,4,5] ![-1,-1,-1,-1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case515 : Classified (fromMask 515) :=
  ⟨1, recognized _ _ ![3,4,0,1,2] ![5,8,9,1,3,6,2,4,7,0] ![1,1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case11 : Classified (fromMask 11) :=
  ⟨1, recognized _ _ ![1,2,3,4,0] ![6,7,0,8,1,2,9,3,4,5] ![-1,-1,-1,-1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case75 : Classified (fromMask 75) :=
  ⟨0, recognized _ _ ![1,2,3,4,0] ![6,7,0,8,1,2,9,3,4,5] ![-1,-1,-1,-1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case7 : Classified (fromMask 7) :=
  ⟨1, recognized _ _ ![1,0,4,3,2] ![2,1,0,8,7,6,5,4,3,9] ![1,1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case519 : Classified (fromMask 519) :=
  ⟨0, recognized _ _ ![1,0,4,3,2] ![2,1,0,8,7,6,5,4,3,9] ![1,1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case551 : Classified (fromMask 551) :=
  ⟨3, recognized _ _ ![1,0,4,3,2] ![2,1,0,8,7,6,5,4,3,9] ![1,1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case807 : Classified (fromMask 807) :=
  ⟨4, recognized _ _ ![2,1,0,4,3] ![0,7,6,4,3,9,2,1,8,5] ![-1,-1,-1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case567 : Classified (fromMask 567) :=
  ⟨4, recognized _ _ ![1,0,4,3,2] ![2,1,0,8,7,6,5,4,3,9] ![1,1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case823 : Classified (fromMask 823) :=
  ⟨5, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![-1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case951 : Classified (fromMask 951) :=
  ⟨4, recognized _ _ ![1,2,3,4,0] ![6,7,0,8,1,2,9,3,4,5] ![1,1,1,1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case15 : Classified (fromMask 15) :=
  ⟨2, recognized _ _ ![1,0,4,3,2] ![2,1,0,8,7,6,5,4,3,9] ![1,1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case79 : Classified (fromMask 79) :=
  ⟨1, recognized _ _ ![3,2,1,0,4] ![6,3,9,1,8,5,0,7,4,2] ![-1,-1,-1,-1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case31 : Classified (fromMask 31) :=
  ⟨1, recognized _ _ ![4,0,1,2,3] ![2,4,5,7,8,9,0,1,3,6] ![-1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case95 : Classified (fromMask 95) :=
  ⟨2, recognized _ _ ![2,3,4,0,1] ![9,3,6,4,7,0,5,8,1,2] ![1,1,1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case223 : Classified (fromMask 223) :=
  ⟨1, recognized _ _ ![2,3,4,0,1] ![9,3,6,4,7,0,5,8,1,2] ![1,1,1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case63 : Classified (fromMask 63) :=
  ⟨0, recognized _ _ ![0,4,3,2,1] ![5,4,2,3,1,0,9,8,7,6] ![-1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case575 : Classified (fromMask 575) :=
  ⟨3, recognized _ _ ![0,4,3,2,1] ![5,4,2,3,1,0,9,8,7,6] ![-1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case831 : Classified (fromMask 831) :=
  ⟨4, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![-1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case959 : Classified (fromMask 959) :=
  ⟨3, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![-1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case127 : Classified (fromMask 127) :=
  ⟨1, recognized _ _ ![0,4,3,2,1] ![5,4,2,3,1,0,9,8,7,6] ![-1,1,1,1,1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case255 : Classified (fromMask 255) :=
  ⟨2, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![-1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case511 : Classified (fromMask 511) :=
  ⟨1, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![-1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private theorem case1023 : Classified (fromMask 1023) :=
  ⟨0, recognized _ _ ![0,1,2,3,4] ![0,1,2,3,4,5,6,7,8,9] ![-1,-1,-1,-1,-1]
    (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide +kernel)⟩

private def masks : List ℕ :=
  [0,1,3,7,11,15,31,63,64,72,74,75,
   79,95,127,192,200,202,216,218,222,223,254,255,
   448,456,472,504,508,510,511,512,513,515,519,551,
   567,575,768,769,800,801,805,807,821,823,831,896,
   928,944,948,949,951,959,960,992,1008,1012,1016,1020,
   1022,1023]

private instance (a b c d : Bool) : Decidable (steps a b c d) := by unfold steps; infer_instance
private instance (w : Word) : Decidable (consistent w) := by unfold consistent; infer_instance

private def pack (a b c d e f g h i j : Bool) : ℕ :=
  1*a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat+64*g.toNat+128*h.toNat+256*i.toNat+512*j.toNat

private theorem exhaustive (a b c d e f g h i j : Bool) :
    consistent ![a,b,c,d,e,f,g,h,i,j] → pack a b c d e f g h i j ∈ masks := by
  revert a b c d e f g h i j
  decide +kernel

private theorem reconstruct (a b c d e f g h i j : Bool) :
    ∀ q, fromMask (pack a b c d e f g h i j) q = (![a,b,c,d,e,f,g,h,i,j] : Word) q := by
  revert a b c d e f g h i j
  decide +kernel

private theorem all_masks (z : ℕ) (hz : z ∈ masks) : Classified (fromMask z) := by
  simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case0
  · exact case1
  · exact case3
  · exact case7
  · exact case11
  · exact case15
  · exact case31
  · exact case63
  · exact case64
  · exact case72
  · exact case74
  · exact case75
  · exact case79
  · exact case95
  · exact case127
  · exact case192
  · exact case200
  · exact case202
  · exact case216
  · exact case218
  · exact case222
  · exact case223
  · exact case254
  · exact case255
  · exact case448
  · exact case456
  · exact case472
  · exact case504
  · exact case508
  · exact case510
  · exact case511
  · exact case512
  · exact case513
  · exact case515
  · exact case519
  · exact case551
  · exact case567
  · exact case575
  · exact case768
  · exact case769
  · exact case800
  · exact case801
  · exact case805
  · exact case807
  · exact case821
  · exact case823
  · exact case831
  · exact case896
  · exact case928
  · exact case944
  · exact case948
  · exact case949
  · exact case951
  · exact case959
  · exact case960
  · exact case992
  · exact case1008
  · exact case1012
  · exact case1016
  · exact case1020
  · exact case1022
  · exact case1023

theorem classify_word (w : Word) (hw : consistent w) :
    ∃ k, Rel {s | accepts (representatives k) s} {s | accepts w s} := by
  have he : ![w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9] = w := by
    funext i; fin_cases i <;> rfl
  have h := all_masks _ (exhaustive (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (he ▸ hw))
  have hr := funext (reconstruct (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9))
  rwa [hr,he] at h

end LeapsInBounds.Proofs.AffineGeneralFive
