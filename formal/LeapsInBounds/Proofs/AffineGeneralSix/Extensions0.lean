module

public import LeapsInBounds.Proofs.AffineGeneralSix.Palette

/-! # Extensions of five-label sign masks

For each first mask, the ten additional packet inequalities are checked
on all 1024 possible second masks. The selected relabeling recovers both
masks of each consistent pair.
-/

namespace LeapsInBounds.Proofs.AffineGeneralSix

private def select0 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (0,23) else
  if b=512 then (1,1) else
  if b=768 then (2,1) else
  if b=832 then (3,1) else
  if b=840 then (4,1) else
  if b=896 then (5,1) else
  if b=960 then (6,1) else
  if b=968 then (7,1) else
  if b=992 then (7,21) else
  if b=1000 then (6,21) else
  if b=1004 then (5,21) else
  if b=1008 then (4,21) else
  if b=1016 then (3,21) else
  if b=1020 then (2,21) else
  if b=1022 then (1,21) else
  (0,21)

public theorem check0 (b : Half) (h : extConsistent (pairWord (0,b))) :
    ∃ k j,palette k j=(0,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (0,b)) →
      palette (select0 b).1 (select0 b).2 = (0,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select1 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (1,23) else
  if b=512 then (8,23) else
  if b=768 then (9,1) else
  if b=832 then (10,1) else
  if b=840 then (5,4) else
  if b=896 then (10,9) else
  if b=960 then (11,9) else
  if b=968 then (6,4) else
  if b=992 then (12,9) else
  if b=1000 then (7,16) else
  if b=1004 then (4,16) else
  if b=1005 then (13,1) else
  if b=1007 then (14,1) else
  (15,1)

public theorem check1 (b : Half) (h : extConsistent (pairWord (1,b))) :
    ∃ k j,palette k j=(1,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (1,b)) →
      palette (select1 b).1 (select1 b).2 = (1,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select3 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (2,23) else
  if b=512 then (9,23) else
  if b=768 then (16,23) else
  if b=832 then (9,4) else
  if b=840 then (2,4) else
  if b=841 then (17,1) else
  if b=896 then (9,9) else
  if b=960 then (10,4) else
  if b=968 then (3,4) else
  if b=969 then (18,1) else
  if b=973 then (19,1) else
  if b=975 then (20,1) else
  if b=1005 then (21,1) else
  if b=1007 then (22,1) else
  (23,1)

public theorem check3 (b : Half) (h : extConsistent (pairWord (3,b))) :
    ∃ k j,palette k j=(3,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (3,b)) →
      palette (select3 b).1 (select3 b).2 = (3,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select7 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (3,23) else
  if b=1 then (4,23) else
  if b=512 then (10,23) else
  if b=513 then (5,15) else
  if b=768 then (9,15) else
  if b=769 then (2,15) else
  if b=777 then (17,23) else
  if b=841 then (24,23) else
  if b=896 then (8,15) else
  if b=897 then (1,15) else
  if b=905 then (25,1) else
  if b=909 then (26,1) else
  if b=911 then (27,1) else
  if b=969 then (28,1) else
  if b=973 then (29,1) else
  if b=975 then (30,1) else
  if b=1005 then (31,1) else
  if b=1007 then (32,1) else
  (33,1)

public theorem check7 (b : Half) (h : extConsistent (pairWord (7,b))) :
    ∃ k j,palette k j=(7,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (7,b)) →
      palette (select7 b).1 (select7 b).2 = (7,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select11 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (5,23) else
  if b=512 then (10,18) else
  if b=768 then (9,18) else
  if b=832 then (8,18) else
  if b=840 then (1,4) else
  if b=841 then (25,23) else
  if b=843 then (26,23) else
  if b=847 then (27,23) else
  if b=975 then (34,1) else
  if b=1007 then (35,1) else
  (36,1)

public theorem check11 (b : Half) (h : extConsistent (pairWord (11,b))) :
    ∃ k j,palette k j=(11,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (11,b)) →
      palette (select11 b).1 (select11 b).2 = (11,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select15 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (6,23) else
  if b=1 then (7,23) else
  if b=512 then (11,23) else
  if b=513 then (6,15) else
  if b=768 then (10,15) else
  if b=769 then (3,15) else
  if b=777 then (18,23) else
  if b=779 then (19,23) else
  if b=783 then (20,23) else
  if b=841 then (28,23) else
  if b=843 then (29,23) else
  if b=847 then (30,23) else
  if b=911 then (34,23) else
  if b=975 then (37,23) else
  if b=1007 then (38,1) else
  (39,1)

public theorem check15 (b : Half) (h : extConsistent (pairWord (15,b))) :
    ∃ k j,palette k j=(15,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (15,b)) →
      palette (select15 b).1 (select15 b).2 = (15,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select31 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (7,10) else
  if b=1 then (6,10) else
  if b=3 then (5,10) else
  if b=512 then (12,23) else
  if b=513 then (7,7) else
  if b=515 then (4,7) else
  if b=523 then (13,23) else
  if b=527 then (14,23) else
  if b=779 then (21,23) else
  if b=783 then (22,23) else
  if b=843 then (31,23) else
  if b=847 then (32,23) else
  if b=911 then (35,23) else
  if b=975 then (38,23) else
  if b=1007 then (40,23) else
  (41,1)

public theorem check31 (b : Half) (h : extConsistent (pairWord (31,b))) :
    ∃ k j,palette k j=(31,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (31,b)) →
      palette (select31 b).1 (select31 b).2 = (31,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select63 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (4,10) else
  if b=1 then (3,10) else
  if b=3 then (2,10) else
  if b=7 then (1,10) else
  if b=15 then (0,12) else
  if b=527 then (15,23) else
  if b=783 then (23,23) else
  if b=847 then (33,23) else
  if b=911 then (36,23) else
  if b=975 then (39,23) else
  if b=1007 then (41,23) else
  (42,23)

public theorem check63 (b : Half) (h : extConsistent (pairWord (63,b))) :
    ∃ k j,palette k j=(63,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (63,b)) →
      palette (select63 b).1 (select63 b).2 = (63,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select64 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (15,10) else
  if b=512 then (25,15) else
  if b=768 then (17,9) else
  if b=832 then (18,9) else
  if b=840 then (13,16) else
  if b=848 then (19,9) else
  if b=856 then (21,16) else
  if b=880 then (21,9) else
  if b=888 then (19,16) else
  if b=1008 then (13,9) else
  if b=1016 then (18,16) else
  if b=1020 then (17,16) else
  if b=1022 then (25,6) else
  (15,19)

public theorem check64 (b : Half) (h : extConsistent (pairWord (64,b))) :
    ∃ k j,palette k j=(64,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (64,b)) →
      palette (select64 b).1 (select64 b).2 = (64,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select72 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (14,10) else
  if b=512 then (28,15) else
  if b=768 then (24,15) else
  if b=832 then (28,9) else
  if b=840 then (14,16) else
  if b=848 then (29,9) else
  if b=856 then (22,16) else
  if b=858 then (35,16) else
  if b=880 then (31,9) else
  if b=888 then (20,16) else
  if b=890 then (34,16) else
  if b=894 then (27,6) else
  if b=895 then (33,19) else
  if b=1022 then (26,6) else
  (23,19)

public theorem check72 (b : Half) (h : extConsistent (pairWord (72,b))) :
    ∃ k j,palette k j=(72,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (72,b)) →
      palette (select72 b).1 (select72 b).2 = (72,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

end LeapsInBounds.Proofs.AffineGeneralSix
