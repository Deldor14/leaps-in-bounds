module

public import LeapsInBounds.Proofs.AffineGeneralSix.Palette

/-! # Extensions of five-label sign masks

For each first mask, the ten additional packet inequalities are checked
on all 1024 possible second masks. The selected relabeling recovers both
masks of each consistent pair.
-/

namespace LeapsInBounds.Proofs.AffineGeneralSix

private def select948 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (42,21) else
  if b=128 then (41,3) else
  if b=160 then (39,3) else
  if b=164 then (36,3) else
  if b=176 then (33,3) else
  if b=180 then (23,3) else
  if b=182 then (15,3) else
  if b=183 then (0,19) else
  if b=191 then (1,19) else
  if b=255 then (2,19) else
  if b=511 then (3,19) else
  (4,19)

public theorem check948 (b : Half) (h : extConsistent (pairWord (948,b))) :
    ∃ k j,palette k j=(948,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (948,b)) →
      palette (select948 b).1 (select948 b).2 = (948,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select949 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (36,18) else
  if b=128 then (39,18) else
  if b=160 then (41,18) else
  if b=164 then (42,18) else
  if b=165 then (36,17) else
  if b=167 then (23,17) else
  if b=175 then (26,8) else
  if b=183 then (15,17) else
  if b=191 then (25,8) else
  if b=255 then (17,14) else
  if b=511 then (18,14) else
  (13,11)

public theorem check949 (b : Half) (h : extConsistent (pairWord (949,b))) :
    ∃ k j,palette k j=(949,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (949,b)) →
      palette (select949 b).1 (select949 b).2 = (949,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select951 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (23,18) else
  if b=1 then (26,7) else
  if b=128 then (33,18) else
  if b=129 then (27,7) else
  if b=133 then (34,17) else
  if b=135 then (20,17) else
  if b=143 then (31,8) else
  if b=165 then (35,17) else
  if b=167 then (22,17) else
  if b=175 then (29,8) else
  if b=183 then (14,17) else
  if b=191 then (28,8) else
  if b=255 then (24,14) else
  if b=511 then (28,14) else
  (14,11)

public theorem check951 (b : Half) (h : extConsistent (pairWord (951,b))) :
    ∃ k j,palette k j=(951,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (951,b)) →
      palette (select951 b).1 (select951 b).2 = (951,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select959 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (15,18) else
  if b=1 then (25,7) else
  if b=3 then (17,17) else
  if b=7 then (18,17) else
  if b=15 then (13,8) else
  if b=135 then (19,17) else
  if b=143 then (21,8) else
  if b=167 then (21,17) else
  if b=175 then (19,8) else
  if b=183 then (13,17) else
  if b=191 then (18,8) else
  if b=255 then (17,8) else
  if b=511 then (25,14) else
  (15,11)

public theorem check959 (b : Half) (h : extConsistent (pairWord (959,b))) :
    ∃ k j,palette k j=(959,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (959,b)) →
      palette (select959 b).1 (select959 b).2 = (959,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select960 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (42,22) else
  if b=16 then (41,22) else
  if b=48 then (39,22) else
  if b=112 then (36,22) else
  if b=176 then (33,22) else
  if b=240 then (23,22) else
  if b=496 then (15,22) else
  if b=1008 then (0,13) else
  if b=1016 then (1,11) else
  if b=1020 then (2,11) else
  if b=1022 then (3,11) else
  (4,11)

public theorem check960 (b : Half) (h : extConsistent (pairWord (960,b))) :
    ∃ k j,palette k j=(960,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (960,b)) →
      palette (select960 b).1 (select960 b).2 = (960,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select992 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (41,0) else
  if b=16 then (40,22) else
  if b=48 then (38,22) else
  if b=112 then (35,22) else
  if b=176 then (32,22) else
  if b=180 then (31,22) else
  if b=240 then (22,22) else
  if b=244 then (21,22) else
  if b=496 then (14,22) else
  if b=500 then (13,22) else
  if b=508 then (4,6) else
  if b=510 then (7,6) else
  if b=511 then (12,22) else
  if b=1020 then (5,11) else
  if b=1022 then (6,11) else
  (7,11)

public theorem check992 (b : Half) (h : extConsistent (pairWord (992,b))) :
    ∃ k j,palette k j=(992,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (992,b)) →
      palette (select992 b).1 (select992 b).2 = (992,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select1008 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (39,0) else
  if b=16 then (38,0) else
  if b=48 then (37,22) else
  if b=112 then (34,22) else
  if b=176 then (30,22) else
  if b=180 then (29,22) else
  if b=182 then (28,22) else
  if b=240 then (20,22) else
  if b=244 then (19,22) else
  if b=246 then (18,22) else
  if b=254 then (3,14) else
  if b=255 then (10,14) else
  if b=510 then (6,14) else
  if b=511 then (11,22) else
  if b=1022 then (7,22) else
  (6,22)

public theorem check1008 (b : Half) (h : extConsistent (pairWord (1008,b))) :
    ∃ k j,palette k j=(1008,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (1008,b)) →
      palette (select1008 b).1 (select1008 b).2 = (1008,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select1012 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (36,0) else
  if b=16 then (35,0) else
  if b=48 then (34,0) else
  if b=176 then (27,22) else
  if b=180 then (26,22) else
  if b=182 then (25,22) else
  if b=183 then (1,5) else
  if b=191 then (8,19) else
  if b=255 then (9,19) else
  if b=511 then (10,19) else
  (5,22)

public theorem check1012 (b : Half) (h : extConsistent (pairWord (1012,b))) :
    ∃ k j,palette k j=(1012,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (1012,b)) →
      palette (select1012 b).1 (select1012 b).2 = (1012,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select1016 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (33,0) else
  if b=16 then (32,0) else
  if b=18 then (31,0) else
  if b=48 then (30,0) else
  if b=50 then (29,0) else
  if b=54 then (28,0) else
  if b=112 then (27,0) else
  if b=114 then (26,0) else
  if b=118 then (25,0) else
  if b=126 then (1,14) else
  if b=127 then (8,14) else
  if b=182 then (24,22) else
  if b=246 then (17,22) else
  if b=254 then (2,14) else
  if b=255 then (9,14) else
  if b=510 then (5,14) else
  if b=511 then (10,22) else
  if b=1022 then (4,22) else
  (3,22)

public theorem check1016 (b : Half) (h : extConsistent (pairWord (1016,b))) :
    ∃ k j,palette k j=(1016,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (1016,b)) →
      palette (select1016 b).1 (select1016 b).2 = (1016,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select1020 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (23,0) else
  if b=16 then (22,0) else
  if b=18 then (21,0) else
  if b=48 then (20,0) else
  if b=50 then (19,0) else
  if b=54 then (18,0) else
  if b=55 then (3,5) else
  if b=63 then (10,5) else
  if b=127 then (9,8) else
  if b=182 then (17,0) else
  if b=183 then (2,5) else
  if b=191 then (9,5) else
  if b=255 then (16,22) else
  if b=511 then (9,22) else
  (2,22)

public theorem check1020 (b : Half) (h : extConsistent (pairWord (1020,b))) :
    ∃ k j,palette k j=(1020,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (1020,b)) →
      palette (select1020 b).1 (select1020 b).2 = (1020,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

end LeapsInBounds.Proofs.AffineGeneralSix
