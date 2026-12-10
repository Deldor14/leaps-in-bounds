module

public import LeapsInBounds.Proofs.AffineGeneralSix.Palette

/-! # Extensions of five-label sign masks

For each first mask, the ten additional packet inequalities are checked
on all 1024 possible second masks. The selected relabeling recovers both
masks of each consistent pair.
-/

namespace LeapsInBounds.Proofs.AffineGeneralSix

private def select222 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (18,10) else
  if b=16 then (28,10) else
  if b=18 then (25,10) else
  if b=19 then (1,17) else
  if b=512 then (13,15) else
  if b=528 then (14,15) else
  if b=530 then (15,15) else
  if b=531 then (0,17) else
  if b=539 then (15,5) else
  if b=543 then (14,5) else
  if b=603 then (23,5) else
  if b=607 then (22,5) else
  if b=639 then (20,5) else
  if b=859 then (33,5) else
  if b=863 then (32,5) else
  if b=895 then (30,5) else
  (27,5)

public theorem check222 (b : Half) (h : extConsistent (pairWord (222,b))) :
    ∃ k j,palette k j=(222,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (222,b)) →
      palette (select222 b).1 (select222 b).2 = (222,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select223 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (3,2) else
  if b=1 then (10,2) else
  if b=3 then (9,7) else
  if b=19 then (8,17) else
  if b=512 then (4,2) else
  if b=513 then (5,7) else
  if b=515 then (2,7) else
  if b=523 then (17,2) else
  if b=527 then (24,20) else
  if b=531 then (1,7) else
  if b=539 then (25,20) else
  if b=543 then (28,20) else
  if b=603 then (26,20) else
  if b=607 then (29,20) else
  if b=639 then (31,20) else
  if b=859 then (27,20) else
  if b=863 then (30,20) else
  if b=895 then (32,20) else
  (33,20)

public theorem check223 (b : Half) (h : extConsistent (pairWord (223,b))) :
    ∃ k j,palette k j=(223,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (223,b)) →
      palette (select223 b).1 (select223 b).2 = (223,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select254 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (17,10) else
  if b=16 then (24,12) else
  if b=18 then (17,12) else
  if b=19 then (2,17) else
  if b=23 then (5,17) else
  if b=31 then (4,12) else
  if b=543 then (13,5) else
  if b=607 then (21,5) else
  if b=639 then (19,5) else
  if b=863 then (31,5) else
  if b=895 then (29,5) else
  (26,5)

public theorem check254 (b : Half) (h : extConsistent (pairWord (254,b))) :
    ∃ k j,palette k j=(254,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (254,b)) →
      palette (select254 b).1 (select254 b).2 = (254,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select255 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (2,2) else
  if b=1 then (9,2) else
  if b=3 then (16,20) else
  if b=7 then (9,12) else
  if b=15 then (2,12) else
  if b=19 then (9,17) else
  if b=23 then (10,12) else
  if b=31 then (3,12) else
  if b=527 then (17,20) else
  if b=543 then (18,20) else
  if b=607 then (19,20) else
  if b=639 then (21,20) else
  if b=863 then (20,20) else
  if b=895 then (22,20) else
  (23,20)

public theorem check255 (b : Half) (h : extConsistent (pairWord (255,b))) :
    ∃ k j,palette k j=(255,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (255,b)) →
      palette (select255 b).1 (select255 b).2 = (255,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select448 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (36,10) else
  if b=16 then (39,10) else
  if b=48 then (41,10) else
  if b=112 then (42,12) else
  if b=624 then (36,9) else
  if b=880 then (23,9) else
  if b=888 then (26,16) else
  if b=1008 then (15,9) else
  if b=1016 then (25,16) else
  if b=1020 then (17,6) else
  if b=1022 then (18,6) else
  (13,19)

public theorem check448 (b : Half) (h : extConsistent (pairWord (448,b))) :
    ∃ k j,palette k j=(448,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (448,b)) →
      palette (select448 b).1 (select448 b).2 = (448,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select456 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (35,10) else
  if b=16 then (38,10) else
  if b=48 then (40,12) else
  if b=112 then (41,12) else
  if b=624 then (39,9) else
  if b=880 then (33,9) else
  if b=888 then (27,16) else
  if b=890 then (34,6) else
  if b=894 then (20,6) else
  if b=895 then (31,19) else
  if b=1022 then (19,6) else
  (21,19)

public theorem check456 (b : Half) (h : extConsistent (pairWord (456,b))) :
    ∃ k j,palette k j=(456,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (456,b)) →
      palette (select456 b).1 (select456 b).2 = (456,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select472 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (34,10) else
  if b=16 then (37,12) else
  if b=18 then (34,12) else
  if b=48 then (38,12) else
  if b=50 then (35,12) else
  if b=112 then (39,12) else
  if b=114 then (36,12) else
  if b=624 then (41,9) else
  if b=626 then (42,15) else
  if b=634 then (36,6) else
  if b=638 then (23,6) else
  if b=639 then (26,19) else
  if b=890 then (35,6) else
  if b=894 then (22,6) else
  if b=895 then (29,19) else
  if b=1022 then (21,6) else
  (19,19)

public theorem check472 (b : Half) (h : extConsistent (pairWord (472,b))) :
    ∃ k j,palette k j=(472,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (472,b)) →
      palette (select472 b).1 (select472 b).2 = (472,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select504 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (27,12) else
  if b=16 then (30,12) else
  if b=18 then (20,12) else
  if b=48 then (32,12) else
  if b=50 then (22,12) else
  if b=54 then (14,12) else
  if b=112 then (33,12) else
  if b=114 then (23,12) else
  if b=118 then (15,12) else
  if b=126 then (0,14) else
  if b=127 then (1,8) else
  if b=638 then (15,6) else
  if b=639 then (25,19) else
  if b=894 then (14,6) else
  if b=895 then (28,19) else
  if b=1022 then (13,6) else
  (18,19)

public theorem check504 (b : Half) (h : extConsistent (pairWord (504,b))) :
    ∃ k j,palette k j=(504,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (504,b)) →
      palette (select504 b).1 (select504 b).2 = (504,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select508 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (26,12) else
  if b=16 then (29,12) else
  if b=18 then (19,12) else
  if b=48 then (31,12) else
  if b=50 then (21,12) else
  if b=54 then (13,12) else
  if b=55 then (4,5) else
  if b=63 then (5,8) else
  if b=127 then (2,8) else
  if b=639 then (17,5) else
  if b=895 then (24,19) else
  (17,19)

public theorem check508 (b : Half) (h : extConsistent (pairWord (508,b))) :
    ∃ k j,palette k j=(508,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (508,b)) →
      palette (select508 b).1 (select508 b).2 = (508,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select510 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (25,12) else
  if b=16 then (28,12) else
  if b=18 then (18,12) else
  if b=19 then (3,17) else
  if b=23 then (6,17) else
  if b=31 then (7,12) else
  if b=55 then (7,5) else
  if b=63 then (6,8) else
  if b=127 then (3,8) else
  if b=639 then (18,5) else
  if b=895 then (28,5) else
  (25,5)

public theorem check510 (b : Half) (h : extConsistent (pairWord (510,b))) :
    ∃ k j,palette k j=(510,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (510,b)) →
      palette (select510 b).1 (select510 b).2 = (510,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

end LeapsInBounds.Proofs.AffineGeneralSix
