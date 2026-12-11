module

public import LeapsInBounds.Proofs.AffineGeneralSix.Palette

/-! # Extensions of five-label sign masks

For each first mask, the ten additional packet inequalities are checked
on all 1024 possible second masks. The selected relabeling recovers both
masks of each consistent pair.
-/

namespace LeapsInBounds.Proofs.AffineGeneralSix

private def select511 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (1,2) else
  if b=1 then (8,20) else
  if b=3 then (9,20) else
  if b=7 then (10,20) else
  if b=15 then (5,12) else
  if b=19 then (10,17) else
  if b=23 then (11,20) else
  if b=31 then (6,12) else
  if b=55 then (12,20) else
  if b=63 then (7,8) else
  if b=127 then (4,8) else
  if b=639 then (13,20) else
  if b=895 then (14,20) else
  (15,20)

public theorem check511 (b : Half) (h : extConsistent (pairWord (511,b))) :
    ∃ k j,palette k j=(511,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (511,b)) →
      palette (select511 b).1 (select511 b).2 = (511,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select512 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (15,21) else
  if b=128 then (14,21) else
  if b=384 then (13,21) else
  if b=896 then (4,9) else
  if b=960 then (7,9) else
  if b=968 then (12,21) else
  if b=992 then (6,13) else
  if b=1000 then (11,21) else
  if b=1004 then (10,16) else
  if b=1008 then (5,13) else
  if b=1016 then (10,21) else
  if b=1020 then (9,21) else
  if b=1022 then (8,21) else
  (1,3)

public theorem check512 (b : Half) (h : extConsistent (pairWord (512,b))) :
    ∃ k j,palette k j=(512,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (512,b)) →
      palette (select512 b).1 (select512 b).2 = (512,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select513 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (25,4) else
  if b=128 then (28,4) else
  if b=384 then (18,4) else
  if b=896 then (3,9) else
  if b=960 then (6,9) else
  if b=968 then (7,4) else
  if b=992 then (7,13) else
  if b=1000 then (6,16) else
  if b=1004 then (3,16) else
  if b=1005 then (18,13) else
  if b=1007 then (28,13) else
  (25,13)

public theorem check513 (b : Half) (h : extConsistent (pairWord (513,b))) :
    ∃ k j,palette k j=(513,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (513,b)) →
      palette (select513 b).1 (select513 b).2 = (513,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select515 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (17,18) else
  if b=128 then (24,18) else
  if b=384 then (17,4) else
  if b=896 then (2,9) else
  if b=960 then (5,9) else
  if b=968 then (4,4) else
  if b=969 then (13,13) else
  if b=973 then (21,13) else
  if b=975 then (31,13) else
  if b=1005 then (19,13) else
  if b=1007 then (29,13) else
  (26,13)

public theorem check515 (b : Half) (h : extConsistent (pairWord (515,b))) :
    ∃ k j,palette k j=(515,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (515,b)) →
      palette (select515 b).1 (select515 b).2 = (515,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select519 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (18,18) else
  if b=1 then (13,7) else
  if b=128 then (28,18) else
  if b=129 then (14,7) else
  if b=384 then (25,18) else
  if b=385 then (15,7) else
  if b=896 then (1,9) else
  if b=897 then (0,15) else
  if b=905 then (15,13) else
  if b=909 then (23,13) else
  if b=911 then (33,13) else
  if b=969 then (14,13) else
  if b=973 then (22,13) else
  if b=975 then (32,13) else
  if b=1005 then (20,13) else
  if b=1007 then (30,13) else
  (27,13)

public theorem check519 (b : Half) (h : extConsistent (pairWord (519,b))) :
    ∃ k j,palette k j=(519,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (519,b)) →
      palette (select519 b).1 (select519 b).2 = (519,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select551 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (19,18) else
  if b=1 then (21,7) else
  if b=128 then (29,18) else
  if b=129 then (22,7) else
  if b=133 then (35,7) else
  if b=384 then (26,18) else
  if b=385 then (23,7) else
  if b=389 then (36,7) else
  if b=397 then (42,14) else
  if b=399 then (41,8) else
  if b=909 then (36,13) else
  if b=911 then (39,13) else
  if b=973 then (35,13) else
  if b=975 then (38,13) else
  if b=1005 then (34,13) else
  if b=1007 then (37,13) else
  (34,11)

public theorem check551 (b : Half) (h : extConsistent (pairWord (551,b))) :
    ∃ k j,palette k j=(551,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (551,b)) →
      palette (select551 b).1 (select551 b).2 = (551,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select567 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (21,18) else
  if b=1 then (19,7) else
  if b=128 then (31,18) else
  if b=129 then (20,7) else
  if b=133 then (34,7) else
  if b=135 then (27,17) else
  if b=143 then (33,8) else
  if b=399 then (39,8) else
  if b=911 then (41,13) else
  if b=975 then (40,13) else
  if b=1007 then (38,11) else
  (35,11)

public theorem check567 (b : Half) (h : extConsistent (pairWord (567,b))) :
    ∃ k j,palette k j=(567,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (567,b)) →
      palette (select567 b).1 (select567 b).2 = (567,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select575 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (13,18) else
  if b=1 then (18,7) else
  if b=3 then (17,7) else
  if b=7 then (25,17) else
  if b=15 then (15,8) else
  if b=135 then (26,17) else
  if b=143 then (23,8) else
  if b=399 then (36,8) else
  if b=911 then (42,13) else
  if b=975 then (41,11) else
  if b=1007 then (39,11) else
  (36,11)

public theorem check575 (b : Half) (h : extConsistent (pairWord (575,b))) :
    ∃ k j,palette k j=(575,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (575,b)) →
      palette (select575 b).1 (select575 b).2 = (575,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select768 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (23,21) else
  if b=128 then (22,21) else
  if b=160 then (20,21) else
  if b=384 then (21,21) else
  if b=416 then (19,21) else
  if b=480 then (18,21) else
  if b=496 then (17,21) else
  if b=992 then (3,13) else
  if b=1000 then (10,13) else
  if b=1004 then (9,16) else
  if b=1008 then (2,13) else
  if b=1016 then (9,13) else
  if b=1020 then (16,21) else
  if b=1022 then (9,3) else
  (2,3)

public theorem check768 (b : Half) (h : extConsistent (pairWord (768,b))) :
    ∃ k j,palette k j=(768,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (768,b)) →
      palette (select768 b).1 (select768 b).2 = (768,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select769 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (26,4) else
  if b=128 then (29,4) else
  if b=160 then (31,4) else
  if b=384 then (19,4) else
  if b=416 then (21,4) else
  if b=480 then (13,4) else
  if b=992 then (4,13) else
  if b=1000 then (5,16) else
  if b=1004 then (2,16) else
  if b=1005 then (17,13) else
  if b=1007 then (24,13) else
  (17,11)

public theorem check769 (b : Half) (h : extConsistent (pairWord (769,b))) :
    ∃ k j,palette k j=(769,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (769,b)) →
      palette (select769 b).1 (select769 b).2 = (769,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

end LeapsInBounds.Proofs.AffineGeneralSix
