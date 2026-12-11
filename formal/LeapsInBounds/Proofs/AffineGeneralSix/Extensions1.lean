module

public import LeapsInBounds.Proofs.AffineGeneralSix.Palette

/-! # Extensions of five-label sign masks

For each first mask, the ten additional packet inequalities are checked
on all 1024 possible second masks. The selected relabeling recovers both
masks of each consistent pair.
-/

namespace LeapsInBounds.Proofs.AffineGeneralSix

private def select74 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (13,10) else
  if b=512 then (18,15) else
  if b=768 then (17,15) else
  if b=832 then (25,9) else
  if b=840 then (15,16) else
  if b=848 then (26,9) else
  if b=856 then (23,16) else
  if b=858 then (36,16) else
  if b=859 then (42,19) else
  if b=863 then (41,19) else
  if b=895 then (39,19) else
  (36,19)

public theorem check74 (b : Half) (h : extConsistent (pairWord (74,b))) :
    ∃ k j,palette k j=(74,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (74,b)) →
      palette (select74 b).1 (select74 b).2 = (74,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select75 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (4,18) else
  if b=512 then (3,18) else
  if b=768 then (2,18) else
  if b=832 then (1,18) else
  if b=840 then (0,18) else
  if b=841 then (15,2) else
  if b=843 then (23,2) else
  if b=847 then (33,2) else
  if b=859 then (36,2) else
  if b=863 then (39,2) else
  if b=895 then (41,2) else
  (42,20)

public theorem check75 (b : Half) (h : extConsistent (pairWord (75,b))) :
    ∃ k j,palette k j=(75,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (75,b)) →
      palette (select75 b).1 (select75 b).2 = (75,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select79 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (7,18) else
  if b=1 then (12,10) else
  if b=512 then (6,18) else
  if b=513 then (7,15) else
  if b=768 then (5,18) else
  if b=769 then (4,15) else
  if b=777 then (13,2) else
  if b=779 then (21,2) else
  if b=783 then (31,2) else
  if b=841 then (14,2) else
  if b=843 then (22,2) else
  if b=847 then (32,2) else
  if b=859 then (35,2) else
  if b=863 then (38,2) else
  if b=895 then (40,20) else
  (41,20)

public theorem check79 (b : Half) (h : extConsistent (pairWord (79,b))) :
    ∃ k j,palette k j=(79,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (79,b)) →
      palette (select79 b).1 (select79 b).2 = (79,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select95 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (6,2) else
  if b=1 then (11,10) else
  if b=3 then (10,7) else
  if b=512 then (7,2) else
  if b=513 then (6,7) else
  if b=515 then (3,7) else
  if b=523 then (18,2) else
  if b=527 then (28,2) else
  if b=779 then (19,2) else
  if b=783 then (29,2) else
  if b=843 then (20,2) else
  if b=847 then (30,2) else
  if b=859 then (34,2) else
  if b=863 then (37,20) else
  if b=895 then (38,20) else
  (39,20)

public theorem check95 (b : Half) (h : extConsistent (pairWord (95,b))) :
    ∃ k j,palette k j=(95,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (95,b)) →
      palette (select95 b).1 (select95 b).2 = (95,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select127 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (5,2) else
  if b=1 then (10,10) else
  if b=3 then (9,10) else
  if b=7 then (8,12) else
  if b=15 then (1,12) else
  if b=527 then (25,2) else
  if b=783 then (26,2) else
  if b=847 then (27,2) else
  if b=863 then (34,20) else
  if b=895 then (35,20) else
  (36,20)

public theorem check127 (b : Half) (h : extConsistent (pairWord (127,b))) :
    ∃ k j,palette k j=(127,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (127,b)) →
      palette (select127 b).1 (select127 b).2 = (127,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select192 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (23,10) else
  if b=16 then (33,10) else
  if b=512 then (26,15) else
  if b=528 then (27,15) else
  if b=592 then (34,9) else
  if b=624 then (35,9) else
  if b=848 then (20,9) else
  if b=856 then (31,16) else
  if b=880 then (22,9) else
  if b=888 then (29,16) else
  if b=1008 then (14,9) else
  if b=1016 then (28,16) else
  if b=1020 then (24,16) else
  if b=1022 then (28,6) else
  (14,19)

public theorem check192 (b : Half) (h : extConsistent (pairWord (192,b))) :
    ∃ k j,palette k j=(192,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (192,b)) →
      palette (select192 b).1 (select192 b).2 = (192,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select200 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (22,10) else
  if b=16 then (32,10) else
  if b=512 then (29,15) else
  if b=528 then (30,15) else
  if b=592 then (37,15) else
  if b=624 then (38,9) else
  if b=848 then (30,9) else
  if b=856 then (32,16) else
  if b=858 then (38,16) else
  if b=880 then (32,9) else
  if b=888 then (30,16) else
  if b=890 then (37,16) else
  if b=894 then (30,6) else
  if b=895 then (32,19) else
  if b=1022 then (29,6) else
  (22,19)

public theorem check200 (b : Half) (h : extConsistent (pairWord (200,b))) :
    ∃ k j,palette k j=(200,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (200,b)) →
      palette (select200 b).1 (select200 b).2 = (200,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select202 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (21,10) else
  if b=16 then (31,10) else
  if b=512 then (19,15) else
  if b=528 then (20,15) else
  if b=592 then (34,15) else
  if b=848 then (27,9) else
  if b=856 then (33,16) else
  if b=858 then (39,16) else
  if b=859 then (41,5) else
  if b=863 then (40,19) else
  if b=895 then (38,19) else
  (35,19)

public theorem check202 (b : Half) (h : extConsistent (pairWord (202,b))) :
    ∃ k j,palette k j=(202,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (202,b)) →
      palette (select202 b).1 (select202 b).2 = (202,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select216 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (20,10) else
  if b=16 then (30,10) else
  if b=18 then (27,10) else
  if b=512 then (31,15) else
  if b=528 then (32,15) else
  if b=530 then (33,15) else
  if b=592 then (38,15) else
  if b=594 then (39,15) else
  if b=602 then (41,6) else
  if b=624 then (40,15) else
  if b=626 then (41,15) else
  if b=634 then (39,6) else
  if b=638 then (33,6) else
  if b=639 then (27,19) else
  if b=858 then (40,16) else
  if b=890 then (38,6) else
  if b=894 then (32,6) else
  if b=895 then (30,19) else
  if b=1022 then (31,6) else
  (20,19)

public theorem check216 (b : Half) (h : extConsistent (pairWord (216,b))) :
    ∃ k j,palette k j=(216,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (216,b)) →
      palette (select216 b).1 (select216 b).2 = (216,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select218 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (19,10) else
  if b=16 then (29,10) else
  if b=18 then (26,10) else
  if b=512 then (21,15) else
  if b=528 then (22,15) else
  if b=530 then (23,15) else
  if b=592 then (35,15) else
  if b=594 then (36,15) else
  if b=602 then (42,16) else
  if b=603 then (36,5) else
  if b=607 then (35,5) else
  if b=639 then (34,5) else
  if b=858 then (41,16) else
  if b=859 then (39,5) else
  if b=863 then (38,5) else
  if b=895 then (37,19) else
  (34,19)

public theorem check218 (b : Half) (h : extConsistent (pairWord (218,b))) :
    ∃ k j,palette k j=(218,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (218,b)) →
      palette (select218 b).1 (select218 b).2 = (218,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

end LeapsInBounds.Proofs.AffineGeneralSix
