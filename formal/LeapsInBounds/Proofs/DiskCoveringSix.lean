module

public import LeapsInBounds.Proofs.DiskCoveringCells
import Mathlib.Tactic

/-! # Six disks of radius 0.55590522 cover the unit disk

This outward rational approximation to the six-disk result of K. Bezdek
(1979) uses six rational centers with one reflection symmetry. Their
clipped nearest-site cells have six, three, four, four, four, and three
vertices. The remaining computations are exact rational inequalities.
-/

namespace LeapsInBounds.Proofs.DiskCoveringSix

open DiskCoveringCells

private noncomputable def radius : ℝ := 27795261/50000000

private noncomputable def site : Fin 6 → Point :=
  ![(16251288277/31250000000, 0),
    (115602168191/250000000000, 690758724471/1000000000000),
    (-354953447999/1000000000000, 572548256007/1000000000000),
    (-22471497271/40000000000, 0),
    (-354953447999/1000000000000, -572548256007/1000000000000),
    (115602168191/250000000000, -690758724471/1000000000000)]

private def flip : Fin 6 → Fin 6 := ![0,5,4,3,2,1]

private theorem flip_site (i : Fin 6) : site (flip i) = mirror (site i) := by
  fin_cases i <;> norm_num [site,flip,mirror]

private theorem cell0 (p : Point) (h : Cell site radius 0 p) :
    sqDist p (site 0) ≤ radius^2 := by
  let v0 : Point := (-41746206911/2000000000000, -20976124497946434587623/163585216002000000000000)
  let v1 : Point := (38037935156805589998137027368172451/380941857967785488177182000000000000, -119130309022057902618409042611905661/380941857967785488177182000000000000)
  let v2 : Point := (58679947627856507069/63481594832031250000, -2855205928079732217522575877151719/7483812774154023550978000000000000)
  let v3 : Point := (58679947627856507069/63481594832031250000, 2855205928079732217522575877151719/7483812774154023550978000000000000)
  let v4 : Point := (38037935156805589998137027368172451/380941857967785488177182000000000000, 119130309022057902618409042611905661/380941857967785488177182000000000000)
  let v5 : Point := (-41746206911/2000000000000, 20976124497946434587623/163585216002000000000000)
  have side0 : 0 ≤ turn v0 v1 p := by
    have he := h.2 (4:Fin 6)
    norm_num [site,radius,score,turn,v0,v1] at he ⊢
    linarith only [he]
  have side1 : 0 ≤ turn v1 v2 p := by
    have he := h.2 (5:Fin 6)
    norm_num [site,radius,score,turn,v1,v2] at he ⊢
    linarith only [he]
  have side2 : 0 ≤ turn v2 v3 p := by
    have he := h.1 (0:Fin 6)
    norm_num [site,radius,score,turn,v2,v3] at he ⊢
    linarith only [he]
  have side3 : 0 ≤ turn v3 v4 p := by
    have he := h.2 (1:Fin 6)
    norm_num [site,radius,score,turn,v3,v4] at he ⊢
    linarith only [he]
  have side4 : 0 ≤ turn v4 v5 p := by
    have he := h.2 (2:Fin 6)
    norm_num [site,radius,score,turn,v4,v5] at he ⊢
    linarith only [he]
  have side5 : 0 ≤ turn v5 v0 p := by
    have he := h.2 (3:Fin 6)
    norm_num [site,radius,score,turn,v5,v0] at he ⊢
    linarith only [he]
  have ball0 : sqDist v0 (site 0) ≤ radius^2 := by norm_num [sqDist,v0,site,radius]
  have ball1 : sqDist v1 (site 0) ≤ radius^2 := by norm_num [sqDist,v1,site,radius]
  have ball2 : sqDist v2 (site 0) ≤ radius^2 := by norm_num [sqDist,v2,site,radius]
  have ball3 : sqDist v3 (site 0) ≤ radius^2 := by norm_num [sqDist,v3,site,radius]
  have ball4 : sqDist v4 (site 0) ≤ radius^2 := by norm_num [sqDist,v4,site,radius]
  have ball5 : sqDist v5 (site 0) ≤ radius^2 := by norm_num [sqDist,v5,site,radius]
  by_cases cut2 : 0 ≤ turn v2 v0 p
  · exact triangle v0 v1 v2 _ _ _ (by norm_num [turn,v0,v1,v2])
      side1 cut2 side0 ball0 ball1 ball2
  have diag2 : 0 ≤ turn v0 v2 p := by rw [turn_swap] at cut2; linarith only [cut2]
  by_cases cut3 : 0 ≤ turn v3 v0 p
  · exact triangle v0 v2 v3 _ _ _ (by norm_num [turn,v0,v2,v3])
      side2 cut3 diag2 ball0 ball2 ball3
  have diag3 : 0 ≤ turn v0 v3 p := by rw [turn_swap] at cut3; linarith only [cut3]
  by_cases cut4 : 0 ≤ turn v4 v0 p
  · exact triangle v0 v3 v4 _ _ _ (by norm_num [turn,v0,v3,v4])
      side3 cut4 diag3 ball0 ball3 ball4
  have diag4 : 0 ≤ turn v0 v4 p := by rw [turn_swap] at cut4; linarith only [cut4]
  exact triangle v0 v4 v5 _ _ _ (by norm_num [turn,v0,v4,v5])
      side4 side5 diag4 ball0 ball4 ball5

private theorem cell1 (p : Point) (h : Cell site radius 1 p) :
    sqDist p (site 1) ≤ radius^2 := by
  let v0 : Point := (38037935156805589998137027368172451/380941857967785488177182000000000000, 119130309022057902618409042611905661/380941857967785488177182000000000000)
  let v1 : Point := (58679947627856507069/63481594832031250000, 2855205928079732217522575877151719/7483812774154023550978000000000000)
  let v2 : Point := (154937200023355787575156468202403/339958980093274951717918000000000000, 1019876826279009962289091998071216663/1019876940279824855153754000000000000)
  have side0 : 0 ≤ turn v0 v1 p := by
    have he := h.2 (0:Fin 6)
    norm_num [site,radius,score,turn,v0,v1] at he ⊢
    linarith only [he]
  have side1 : 0 ≤ turn v1 v2 p := by
    have he := h.1 (1:Fin 6)
    norm_num [site,radius,score,turn,v1,v2] at he ⊢
    linarith only [he]
  have side2 : 0 ≤ turn v2 v0 p := by
    have he := h.2 (2:Fin 6)
    norm_num [site,radius,score,turn,v2,v0] at he ⊢
    linarith only [he]
  have ball0 : sqDist v0 (site 1) ≤ radius^2 := by norm_num [sqDist,v0,site,radius]
  have ball1 : sqDist v1 (site 1) ≤ radius^2 := by norm_num [sqDist,v1,site,radius]
  have ball2 : sqDist v2 (site 1) ≤ radius^2 := by norm_num [sqDist,v2,site,radius]
  exact triangle v0 v1 v2 _ _ _ (by norm_num [turn,v0,v1,v2])
      side1 side2 side0 ball0 ball1 ball2

private theorem cell2 (p : Point) (h : Cell site radius 2 p) :
    sqDist p (site 2) ≤ radius^2 := by
  let v0 : Point := (-1610519207803363007441/1797719781680000000000, 65333006570001823176670859293129/147040189398595541221680000000000)
  let v1 : Point := (-41746206911/2000000000000, 20976124497946434587623/163585216002000000000000)
  let v2 : Point := (38037935156805589998137027368172451/380941857967785488177182000000000000, 119130309022057902618409042611905661/380941857967785488177182000000000000)
  let v3 : Point := (154937200023355787575156468202403/339958980093274951717918000000000000, 1019876826279009962289091998071216663/1019876940279824855153754000000000000)
  have side0 : 0 ≤ turn v0 v1 p := by
    have he := h.2 (3:Fin 6)
    norm_num [site,radius,score,turn,v0,v1] at he ⊢
    linarith only [he]
  have side1 : 0 ≤ turn v1 v2 p := by
    have he := h.2 (0:Fin 6)
    norm_num [site,radius,score,turn,v1,v2] at he ⊢
    linarith only [he]
  have side2 : 0 ≤ turn v2 v3 p := by
    have he := h.2 (1:Fin 6)
    norm_num [site,radius,score,turn,v2,v3] at he ⊢
    linarith only [he]
  have side3 : 0 ≤ turn v3 v0 p := by
    have he := h.1 (2:Fin 6)
    norm_num [site,radius,score,turn,v3,v0] at he ⊢
    linarith only [he]
  have ball0 : sqDist v0 (site 2) ≤ radius^2 := by norm_num [sqDist,v0,site,radius]
  have ball1 : sqDist v1 (site 2) ≤ radius^2 := by norm_num [sqDist,v1,site,radius]
  have ball2 : sqDist v2 (site 2) ≤ radius^2 := by norm_num [sqDist,v2,site,radius]
  have ball3 : sqDist v3 (site 2) ≤ radius^2 := by norm_num [sqDist,v3,site,radius]
  by_cases cut2 : 0 ≤ turn v2 v0 p
  · exact triangle v0 v1 v2 _ _ _ (by norm_num [turn,v0,v1,v2])
      side1 cut2 side0 ball0 ball1 ball2
  have diag2 : 0 ≤ turn v0 v2 p := by rw [turn_swap] at cut2; linarith only [cut2]
  exact triangle v0 v2 v3 _ _ _ (by norm_num [turn,v0,v2,v3])
      side2 side3 diag2 ball0 ball2 ball3

private theorem cell3 (p : Point) (h : Cell site radius 3 p) :
    sqDist p (site 3) ≤ radius^2 := by
  let v0 : Point := (-1610519207803363007441/1797719781680000000000, -65333006570001823176670859293129/147040189398595541221680000000000)
  let v1 : Point := (-41746206911/2000000000000, -20976124497946434587623/163585216002000000000000)
  let v2 : Point := (-41746206911/2000000000000, 20976124497946434587623/163585216002000000000000)
  let v3 : Point := (-1610519207803363007441/1797719781680000000000, 65333006570001823176670859293129/147040189398595541221680000000000)
  have side0 : 0 ≤ turn v0 v1 p := by
    have he := h.2 (4:Fin 6)
    norm_num [site,radius,score,turn,v0,v1] at he ⊢
    linarith only [he]
  have side1 : 0 ≤ turn v1 v2 p := by
    have he := h.2 (0:Fin 6)
    norm_num [site,radius,score,turn,v1,v2] at he ⊢
    linarith only [he]
  have side2 : 0 ≤ turn v2 v3 p := by
    have he := h.2 (2:Fin 6)
    norm_num [site,radius,score,turn,v2,v3] at he ⊢
    linarith only [he]
  have side3 : 0 ≤ turn v3 v0 p := by
    have he := h.1 (3:Fin 6)
    norm_num [site,radius,score,turn,v3,v0] at he ⊢
    linarith only [he]
  have ball0 : sqDist v0 (site 3) ≤ radius^2 := by norm_num [sqDist,v0,site,radius]
  have ball1 : sqDist v1 (site 3) ≤ radius^2 := by norm_num [sqDist,v1,site,radius]
  have ball2 : sqDist v2 (site 3) ≤ radius^2 := by norm_num [sqDist,v2,site,radius]
  have ball3 : sqDist v3 (site 3) ≤ radius^2 := by norm_num [sqDist,v3,site,radius]
  by_cases cut2 : 0 ≤ turn v2 v0 p
  · exact triangle v0 v1 v2 _ _ _ (by norm_num [turn,v0,v1,v2])
      side1 cut2 side0 ball0 ball1 ball2
  have diag2 : 0 ≤ turn v0 v2 p := by rw [turn_swap] at cut2; linarith only [cut2]
  exact triangle v0 v2 v3 _ _ _ (by norm_num [turn,v0,v2,v3])
      side2 side3 diag2 ball0 ball2 ball3

private theorem cells (i : Fin 6) (p : Point) (h : Cell site radius i p) :
    sqDist p (site i) ≤ radius^2 := by
  fin_cases i
  · exact cell0 p h
  · exact cell1 p h
  · exact cell2 p h
  · exact cell3 p h
  · change sqDist p (site 4) ≤ radius^2
    rw [← reflect_sqDist flip_site 4 p]
    exact cell2 (mirror p) (reflect_cell (flip := flip) (by decide) flip_site (i := 4) h)
  · change sqDist p (site 5) ≤ radius^2
    rw [← reflect_sqDist flip_site 5 p]
    exact cell1 (mirror p) (reflect_cell (flip := flip) (by decide) flip_site (i := 5) h)

public theorem upper : DiskCovering.RadicalUpperBound 6 [(27795261,1)] 50000000 := by
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using
    cover site radius (by norm_num [radius]) cells

end LeapsInBounds.Proofs.DiskCoveringSix
