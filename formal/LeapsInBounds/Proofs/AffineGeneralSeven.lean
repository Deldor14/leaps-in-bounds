module

public import LeapsInBounds.Proofs.AffineGeneralSeven.Witness
import LeapsInBounds.Proofs.AffineGeneralSeven.Block0
import LeapsInBounds.Proofs.AffineGeneralSeven.Block1
import LeapsInBounds.Proofs.AffineGeneralSeven.Block2
import LeapsInBounds.Proofs.AffineGeneralSeven.Block3
import LeapsInBounds.Proofs.AffineGeneralSeven.Block4
import LeapsInBounds.Proofs.AffineGeneralSeven.Block5
import LeapsInBounds.Proofs.AffineGeneralSeven.Block6
import LeapsInBounds.Proofs.AffineGeneralSeven.Block7

import Mathlib.Tactic

/-! # The 922 types of seven affine lines in general position

For every arrangement the Helly and divided-difference lemmas produce
a word satisfying the four-label packets. Testing each packet as soon
as its last sign is chosen leaves 24,698 words. Each surviving word has
a checked signed relabeling to one of 922 representatives. The count is
attributed to R. Klee (1938) by G. Ringel (1956). -/

namespace LeapsInBounds.Proofs.AffineGeneralSeven

open LineArrangement AffineSimple

private theorem first : extensions 10 0 0 = [0,512,768,896,832,960,992,1008,8,136,392,904,968,1000,1016,12,140,396,172,428,492,1004,508,1020,14,142,174,190,254,510,1022,1,513,769,833,849,881,1009,3,515,19,531,595,851,627,883,1011,7,23,55,119,631,887,1015,15,31,63,191,127,255,511,1023] := by decide +kernel

private theorem classify (A : Arrangement 7) (general : A.IsGeneral) :
    ∃ k, AffineSimple.Rel {s | accepts (representative k) s} A.covectors := by
  obtain ⟨g,model⟩ := AffineLineSweep.model A
  obtain ⟨mono,nog⟩ := general_graph g model general
  have P := word_patterns g mono (offset_ne g mono nog)
  obtain ⟨a,ha,hw⟩ := encoded_base g mono
  let z := encode (word g)
  have cover : Complete (z%2^20) := by
    rw [first] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact class0 _ hw
    · exact class512 _ hw
    · exact class768 _ hw
    · exact class896 _ hw
    · exact class832 _ hw
    · exact class960 _ hw
    · exact class992 _ hw
    · exact class1008 _ hw
    · exact class8 _ hw
    · exact class136 _ hw
    · exact class392 _ hw
    · exact class904 _ hw
    · exact class968 _ hw
    · exact class1000 _ hw
    · exact class1016 _ hw
    · exact class12 _ hw
    · exact class140 _ hw
    · exact class396 _ hw
    · exact class172 _ hw
    · exact class428 _ hw
    · exact class492 _ hw
    · exact class1004 _ hw
    · exact class508 _ hw
    · exact class1020 _ hw
    · exact class14 _ hw
    · exact class142 _ hw
    · exact class174 _ hw
    · exact class190 _ hw
    · exact class254 _ hw
    · exact class510 _ hw
    · exact class1022 _ hw
    · exact class1 _ hw
    · exact class513 _ hw
    · exact class769 _ hw
    · exact class833 _ hw
    · exact class849 _ hw
    · exact class881 _ hw
    · exact class1009 _ hw
    · exact class3 _ hw
    · exact class515 _ hw
    · exact class19 _ hw
    · exact class531 _ hw
    · exact class595 _ hw
    · exact class851 _ hw
    · exact class627 _ hw
    · exact class883 _ hw
    · exact class1011 _ hw
    · exact class7 _ hw
    · exact class23 _ hw
    · exact class55 _ hw
    · exact class119 _ hw
    · exact class631 _ hw
    · exact class887 _ hw
    · exact class1015 _ hw
    · exact class15 _ hw
    · exact class31 _ hw
    · exact class63 _ hw
    · exact class191 _ hw
    · exact class127 _ hw
    · exact class255 _ hw
    · exact class511 _ hw
    · exact class1023 _ hw
  obtain ⟨k,rel⟩ := cover ((z >>> 20)%2^15) (allowed_word g mono)
  have joined : z%2^20 + 2^20 * ((z >>> 20)%2^15) = z%2^35 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.mod_mul (a:=2^20) (b:=2^15) (x:=z)).symm
  have eqw : decode (z%2^35) = word g := by
    funext j
    change (z%2^35).testBit j.val = _
    rw [Nat.testBit_mod_two_pow]
    simpa only [j.isLt,decide_true,Bool.true_and,decode,z] using congrFun (decode_encode (word g)) j
  rw [joined,eqw] at rel
  have link : AffineSimple.Rel g.patterns A.covectors := model
  rw [P] at link
  exact ⟨k,rel.trans link⟩

public theorem upper : GeneralUpperBound 7 922 := by
  intro A hA
  choose k h using fun i => classify (A i) (hA i)
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by simp)
  exact ⟨i,j,hij,(h i).symm.trans (eq.symm ▸ h j)⟩

end LeapsInBounds.Proofs.AffineGeneralSeven
