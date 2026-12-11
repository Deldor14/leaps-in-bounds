module

public import LeapsInBounds.Proofs.AffineGeneralSix.Palette

/-! # Extensions of five-label sign masks

For each first mask, the ten additional packet inequalities are checked
on all 1024 possible second masks. The selected relabeling recovers both
masks of each consistent pair.
-/

namespace LeapsInBounds.Proofs.AffineGeneralSix

private def select800 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (33,21) else
  if b=128 then (32,21) else
  if b=160 then (30,21) else
  if b=164 then (27,21) else
  if b=384 then (31,21) else
  if b=416 then (29,21) else
  if b=420 then (26,21) else
  if b=480 then (28,21) else
  if b=484 then (25,21) else
  if b=492 then (1,6) else
  if b=496 then (24,21) else
  if b=500 then (17,3) else
  if b=508 then (2,6) else
  if b=510 then (5,6) else
  if b=511 then (4,3) else
  if b=1004 then (8,16) else
  if b=1020 then (9,6) else
  if b=1022 then (10,3) else
  (3,3)

public theorem check800 (b : Half) (h : extConsistent (pairWord (800,b))) :
    ∃ k j,palette k j=(800,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (800,b)) →
      palette (select800 b).1 (select800 b).2 = (800,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select801 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (27,4) else
  if b=128 then (30,4) else
  if b=160 then (32,4) else
  if b=164 then (33,4) else
  if b=384 then (20,4) else
  if b=416 then (22,4) else
  if b=420 then (23,4) else
  if b=480 then (14,4) else
  if b=484 then (15,4) else
  if b=492 then (0,16) else
  if b=493 then (15,14) else
  if b=495 then (14,14) else
  if b=511 then (13,14) else
  if b=1004 then (1,16) else
  if b=1005 then (25,11) else
  if b=1007 then (28,11) else
  (18,11)

public theorem check801 (b : Half) (h : extConsistent (pairWord (801,b))) :
    ∃ k j,palette k j=(801,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (801,b)) →
      palette (select801 b).1 (select801 b).2 = (801,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select805 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (34,18) else
  if b=128 then (37,18) else
  if b=160 then (38,4) else
  if b=164 then (39,4) else
  if b=165 then (41,17) else
  if b=384 then (34,4) else
  if b=416 then (35,4) else
  if b=420 then (36,4) else
  if b=421 then (42,17) else
  if b=429 then (36,14) else
  if b=431 then (35,14) else
  if b=493 then (23,14) else
  if b=495 then (22,14) else
  if b=511 then (21,14) else
  if b=1005 then (26,11) else
  if b=1007 then (29,11) else
  (19,11)

public theorem check805 (b : Half) (h : extConsistent (pairWord (805,b))) :
    ∃ k j,palette k j=(805,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (805,b)) →
      palette (select805 b).1 (select805 b).2 = (805,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select807 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (20,18) else
  if b=1 then (31,7) else
  if b=128 then (30,18) else
  if b=129 then (32,7) else
  if b=133 then (38,7) else
  if b=165 then (40,17) else
  if b=384 then (27,18) else
  if b=385 then (33,7) else
  if b=389 then (39,7) else
  if b=397 then (41,14) else
  if b=399 then (40,14) else
  if b=421 then (41,7) else
  if b=429 then (39,14) else
  if b=431 then (38,14) else
  if b=493 then (33,14) else
  if b=495 then (32,14) else
  if b=511 then (31,14) else
  if b=1005 then (27,11) else
  if b=1007 then (30,11) else
  (20,11)

public theorem check807 (b : Half) (h : extConsistent (pairWord (807,b))) :
    ∃ k j,palette k j=(807,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (807,b)) →
      palette (select807 b).1 (select807 b).2 = (807,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select821 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (35,18) else
  if b=128 then (38,18) else
  if b=160 then (40,18) else
  if b=164 then (41,4) else
  if b=165 then (39,17) else
  if b=167 then (33,17) else
  if b=175 then (27,8) else
  if b=431 then (34,14) else
  if b=495 then (20,14) else
  if b=511 then (19,14) else
  if b=1007 then (31,11) else
  (21,11)

public theorem check821 (b : Half) (h : extConsistent (pairWord (821,b))) :
    ∃ k j,palette k j=(821,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (821,b)) →
      palette (select821 b).1 (select821 b).2 = (821,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select823 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (22,18) else
  if b=1 then (29,7) else
  if b=128 then (32,18) else
  if b=129 then (30,7) else
  if b=133 then (37,17) else
  if b=135 then (30,17) else
  if b=143 then (32,8) else
  if b=165 then (38,17) else
  if b=167 then (32,17) else
  if b=175 then (30,8) else
  if b=399 then (38,8) else
  if b=431 then (37,14) else
  if b=495 then (30,14) else
  if b=511 then (29,14) else
  if b=1007 then (32,11) else
  (22,11)

public theorem check823 (b : Half) (h : extConsistent (pairWord (823,b))) :
    ∃ k j,palette k j=(823,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (823,b)) →
      palette (select823 b).1 (select823 b).2 = (823,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select831 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (14,18) else
  if b=1 then (28,7) else
  if b=3 then (24,17) else
  if b=7 then (28,17) else
  if b=15 then (14,8) else
  if b=135 then (29,17) else
  if b=143 then (22,8) else
  if b=167 then (31,17) else
  if b=175 then (20,8) else
  if b=399 then (35,8) else
  if b=431 then (34,8) else
  if b=495 then (27,14) else
  if b=511 then (26,14) else
  if b=1007 then (33,11) else
  (23,11)

public theorem check831 (b : Half) (h : extConsistent (pairWord (831,b))) :
    ∃ k j,palette k j=(831,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (831,b)) →
      palette (select831 b).1 (select831 b).2 = (831,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select896 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (36,21) else
  if b=128 then (35,21) else
  if b=160 then (34,21) else
  if b=176 then (27,3) else
  if b=240 then (26,3) else
  if b=496 then (25,3) else
  if b=1008 then (1,13) else
  if b=1016 then (8,13) else
  if b=1020 then (9,11) else
  if b=1022 then (10,11) else
  (5,3)

public theorem check896 (b : Half) (h : extConsistent (pairWord (896,b))) :
    ∃ k j,palette k j=(896,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (896,b)) →
      palette (select896 b).1 (select896 b).2 = (896,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select928 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (39,21) else
  if b=128 then (38,21) else
  if b=160 then (37,21) else
  if b=164 then (34,3) else
  if b=176 then (30,3) else
  if b=180 then (20,3) else
  if b=240 then (29,3) else
  if b=244 then (19,3) else
  if b=496 then (28,3) else
  if b=500 then (18,3) else
  if b=508 then (3,6) else
  if b=510 then (6,6) else
  if b=511 then (7,3) else
  if b=1020 then (10,6) else
  if b=1022 then (11,11) else
  (6,3)

public theorem check928 (b : Half) (h : extConsistent (pairWord (928,b))) :
    ∃ k j,palette k j=(928,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (928,b)) →
      palette (select928 b).1 (select928 b).2 = (928,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select944 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (41,21) else
  if b=128 then (40,21) else
  if b=160 then (38,3) else
  if b=164 then (35,3) else
  if b=176 then (32,3) else
  if b=180 then (22,3) else
  if b=182 then (14,3) else
  if b=240 then (31,3) else
  if b=244 then (21,3) else
  if b=246 then (13,3) else
  if b=254 then (4,14) else
  if b=255 then (5,19) else
  if b=510 then (7,14) else
  if b=511 then (6,19) else
  if b=1022 then (12,11) else
  (7,19)

public theorem check944 (b : Half) (h : extConsistent (pairWord (944,b))) :
    ∃ k j,palette k j=(944,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (944,b)) →
      palette (select944 b).1 (select944 b).2 = (944,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

end LeapsInBounds.Proofs.AffineGeneralSix
