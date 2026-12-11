module

public import LeapsInBounds.Proofs.AffineGeneralSix.Palette
import Mathlib.Tactic
import LeapsInBounds.Proofs.AffineGeneralSix.Extensions0
import LeapsInBounds.Proofs.AffineGeneralSix.Extensions1
import LeapsInBounds.Proofs.AffineGeneralSix.Extensions2
import LeapsInBounds.Proofs.AffineGeneralSix.Extensions3
import LeapsInBounds.Proofs.AffineGeneralSix.Extensions4
import LeapsInBounds.Proofs.AffineGeneralSix.Extensions5
import LeapsInBounds.Proofs.AffineGeneralSix.Extensions6

namespace LeapsInBounds.Proofs.AffineGeneralSix

open AffineSimple

private def firstMasks : List Half :=
  [0,1,3,7,11,15,31,63,64,72,74,75,79,95,127,192,200,202,216,218,222,223,254,255,448,456,472,504,508,510,511,512,513,515,519,551,567,575,768,769,800,801,805,807,821,823,831,896,928,944,948,949,951,959,960,992,1008,1012,1016,1020,1022,1023]

private theorem all_first : ∀ a : Half, baseConsistent (pairWord (a,0)) → a ∈ firstMasks := by decide +kernel

public theorem classify_word (w : Word) (hlo : baseConsistent w) (hhi : extConsistent w) :
    ∃ k,Rel {s | accepts (pairWord (representatives k)) s} {s | accepts w s} := by
  obtain ⟨⟨a,b⟩,rfl⟩ := pair_surj w
  have ha := all_first a hlo
  have H : ∃ k j,palette k j=(a,b) := by
    simp only [firstMasks,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check0 _ hhi
    · exact check1 _ hhi
    · exact check3 _ hhi
    · exact check7 _ hhi
    · exact check11 _ hhi
    · exact check15 _ hhi
    · exact check31 _ hhi
    · exact check63 _ hhi
    · exact check64 _ hhi
    · exact check72 _ hhi
    · exact check74 _ hhi
    · exact check75 _ hhi
    · exact check79 _ hhi
    · exact check95 _ hhi
    · exact check127 _ hhi
    · exact check192 _ hhi
    · exact check200 _ hhi
    · exact check202 _ hhi
    · exact check216 _ hhi
    · exact check218 _ hhi
    · exact check222 _ hhi
    · exact check223 _ hhi
    · exact check254 _ hhi
    · exact check255 _ hhi
    · exact check448 _ hhi
    · exact check456 _ hhi
    · exact check472 _ hhi
    · exact check504 _ hhi
    · exact check508 _ hhi
    · exact check510 _ hhi
    · exact check511 _ hhi
    · exact check512 _ hhi
    · exact check513 _ hhi
    · exact check515 _ hhi
    · exact check519 _ hhi
    · exact check551 _ hhi
    · exact check567 _ hhi
    · exact check575 _ hhi
    · exact check768 _ hhi
    · exact check769 _ hhi
    · exact check800 _ hhi
    · exact check801 _ hhi
    · exact check805 _ hhi
    · exact check807 _ hhi
    · exact check821 _ hhi
    · exact check823 _ hhi
    · exact check831 _ hhi
    · exact check896 _ hhi
    · exact check928 _ hhi
    · exact check944 _ hhi
    · exact check948 _ hhi
    · exact check949 _ hhi
    · exact check951 _ hhi
    · exact check959 _ hhi
    · exact check960 _ hhi
    · exact check992 _ hhi
    · exact check1008 _ hhi
    · exact check1012 _ hhi
    · exact check1016 _ hhi
    · exact check1020 _ hhi
    · exact check1022 _ hhi
    · exact check1023 _ hhi
  obtain ⟨k,j,h⟩ := H
  exact ⟨k,h ▸ palette_rel k j⟩

end LeapsInBounds.Proofs.AffineGeneralSix
