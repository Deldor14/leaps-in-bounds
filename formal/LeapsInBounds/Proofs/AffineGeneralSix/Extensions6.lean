module

public import LeapsInBounds.Proofs.AffineGeneralSix.Palette

/-! # Extensions of five-label sign masks

For each first mask, the ten additional packet inequalities are checked
on all 1024 possible second masks. The selected relabeling recovers both
masks of each consistent pair.
-/

namespace LeapsInBounds.Proofs.AffineGeneralSix

private def select1022 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (15,0) else
  if b=16 then (14,0) else
  if b=18 then (13,0) else
  if b=19 then (4,17) else
  if b=23 then (7,17) else
  if b=31 then (12,8) else
  if b=55 then (6,5) else
  if b=63 then (11,8) else
  if b=127 then (10,8) else
  if b=183 then (5,5) else
  if b=191 then (10,0) else
  if b=255 then (9,0) else
  if b=511 then (8,22) else
  (1,22)

public theorem check1022 (b : Half) (h : extConsistent (pairWord (1022,b))) :
    ∃ k j,palette k j=(1022,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (1022,b)) →
      palette (select1022 b).1 (select1022 b).2 = (1022,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

private def select1023 (b : Half) : Fin 43 × Fin 24 :=
  if b=0 then (0,20) else
  if b=1 then (1,20) else
  if b=3 then (2,20) else
  if b=7 then (3,20) else
  if b=15 then (4,20) else
  if b=19 then (5,20) else
  if b=23 then (6,20) else
  if b=31 then (7,20) else
  if b=55 then (7,0) else
  if b=63 then (6,0) else
  if b=127 then (5,0) else
  if b=183 then (4,0) else
  if b=191 then (3,0) else
  if b=255 then (2,0) else
  if b=511 then (1,0) else
  (0,22)

public theorem check1023 (b : Half) (h : extConsistent (pairWord (1023,b))) :
    ∃ k j,palette k j=(1023,b) := by
  have check : ∀ b : Half,extConsistent (pairWord (1023,b)) →
      palette (select1023 b).1 (select1023 b).2 = (1023,b) := by decide +kernel
  exact ⟨_,_,check b h⟩

end LeapsInBounds.Proofs.AffineGeneralSix
