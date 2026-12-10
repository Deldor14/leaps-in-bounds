module

public import LeapsInBounds.Proofs.DiskCoveringCells
import Mathlib.Tactic

/-! # A rational five-disk covering at the Neville radius, rounded upward

Neville's five-disk configuration (1915) has a central contact of three
disks and two symmetric pairs of centers. The rational sites below give
radius 0.60938287. Three clipped nearest-site polygons suffice, the
other two following by reflection. Every polygon vertex and every
membership test below uses exact rational arithmetic.
-/

namespace LeapsInBounds.Proofs.DiskCoveringFive

open DiskCoveringCells

private noncomputable def radius : ℝ := 60938287/100000000

private noncomputable def site : Fin 5 → Point :=
  ![(580836291667/1000000000000, 0),
    (254422127001/1000000000000, 187736834801/250000000000),
    (-514273286207/1000000000000, 183995267971/500000000000),
    (-514273286207/1000000000000, -183995267971/500000000000),
    (254422127001/1000000000000, -187736834801/250000000000)]

private def mirror (p : Point) : Point := (p.1,-p.2)
private def flip : Fin 5 → Fin 5 := ![0,4,3,2,1]

private theorem flip_site (i : Fin 5) : site (flip i) = mirror (site i) := by
  fin_cases i <;> norm_num [site,flip,mirror]

private theorem score_flip (i : Fin 5) (p : Point) :
    score (site i) (mirror p) = score (site (flip i)) p := by
  rw [flip_site]
  simp only [mirror,score]
  ring

private theorem cell_flip {i : Fin 5} {p : Point} (h : Cell site radius i p) :
    Cell site radius (flip i) (mirror p) := by
  have inv : ∀ i,flip (flip i)=i := by decide
  exact ⟨fun j => (score_flip j p) ▸ h.1 (flip j),fun j => by
    rw [score_flip,score_flip,inv]
    exact h.2 (flip j)⟩

private theorem dist_flip (i : Fin 5) (p : Point) :
    sqDist (mirror p) (site (flip i)) = sqDist p (site i) := by
  rw [flip_site]
  simp only [sqDist,mirror]
  ring

private theorem cell0 (p : Point) (h : Cell site radius 0 p) :
    sqDist p (site 0) ≤ radius^2 := by
  let v0 : Point := (376482818098336942709610441334873/8778153753084929396836550000000000, -37322116879428437818828883757807811/175563075061698587936731000000000000)
  let v1 : Point := (966023315468035393638889/1161672583334000000000000, -9690213837027079705823720163585713/17447098709618085104522720000000000)
  let v2 : Point := (966023315468035393638889/1161672583334000000000000, 9690213837027079705823720163585713/17447098709618085104522720000000000)
  let v3 : Point := (376482818098336942709610441334873/8778153753084929396836550000000000, 37322116879428437818828883757807811/175563075061698587936731000000000000)
  let v4 : Point := (-15630812432888759158831/547554788937000000000000, 0)
  have side0 : 0 ≤ turn v0 v1 p := by
    have he := h.2 (4:Fin 5)
    norm_num [site,radius,score,turn,v0,v1] at he ⊢
    linarith only [he]
  have side1 : 0 ≤ turn v1 v2 p := by
    have he := h.1 (0:Fin 5)
    norm_num [site,radius,score,turn,v1,v2] at he ⊢
    linarith only [he]
  have side2 : 0 ≤ turn v2 v3 p := by
    have he := h.2 (1:Fin 5)
    norm_num [site,radius,score,turn,v2,v3] at he ⊢
    linarith only [he]
  have side3 : 0 ≤ turn v3 v4 p := by
    have he := h.2 (2:Fin 5)
    norm_num [site,radius,score,turn,v3,v4] at he ⊢
    linarith only [he]
  have side4 : 0 ≤ turn v4 v0 p := by
    have he := h.2 (3:Fin 5)
    norm_num [site,radius,score,turn,v4,v0] at he ⊢
    linarith only [he]
  have ball0 : sqDist v0 (site 0) ≤ radius^2 := by norm_num [sqDist,v0,site,radius]
  have ball1 : sqDist v1 (site 0) ≤ radius^2 := by norm_num [sqDist,v1,site,radius]
  have ball2 : sqDist v2 (site 0) ≤ radius^2 := by norm_num [sqDist,v2,site,radius]
  have ball3 : sqDist v3 (site 0) ≤ radius^2 := by norm_num [sqDist,v3,site,radius]
  have ball4 : sqDist v4 (site 0) ≤ radius^2 := by norm_num [sqDist,v4,site,radius]
  by_cases cut2 : 0 ≤ turn v2 v0 p
  · exact triangle v0 v1 v2 _ _ _ (by norm_num [turn,v0,v1,v2])
      side1 cut2 side0 ball0 ball1 ball2
  have diag2 : 0 ≤ turn v0 v2 p := by rw [turn_swap] at cut2; linarith only [cut2]
  by_cases cut3 : 0 ≤ turn v3 v0 p
  · exact triangle v0 v2 v3 _ _ _ (by norm_num [turn,v0,v2,v3])
      side2 cut3 diag2 ball0 ball2 ball3
  have diag3 : 0 ≤ turn v0 v3 p := by rw [turn_swap] at cut3; linarith only [cut3]
  exact triangle v0 v3 v4 _ _ _ (by norm_num [turn,v0,v3,v4])
      side3 side4 diag3 ball0 ball3 ball4

private theorem cell1 (p : Point) (h : Cell site radius 1 p) :
    sqDist p (site 1) ≤ radius^2 := by
  let v0 : Point := (376482818098336942709610441334873/8778153753084929396836550000000000, 37322116879428437818828883757807811/175563075061698587936731000000000000)
  let v1 : Point := (966023315468035393638889/1161672583334000000000000, 9690213837027079705823720163585713/17447098709618085104522720000000000)
  let v2 : Point := (-154853974936231740428941535215838119/479817090771445382729170000000000000, 227070850229940468159999535160640983/239908545385722691364585000000000000)
  have side0 : 0 ≤ turn v0 v1 p := by
    have he := h.2 (0:Fin 5)
    norm_num [site,radius,score,turn,v0,v1] at he ⊢
    linarith only [he]
  have side1 : 0 ≤ turn v1 v2 p := by
    have he := h.1 (1:Fin 5)
    norm_num [site,radius,score,turn,v1,v2] at he ⊢
    linarith only [he]
  have side2 : 0 ≤ turn v2 v0 p := by
    have he := h.2 (2:Fin 5)
    norm_num [site,radius,score,turn,v2,v0] at he ⊢
    linarith only [he]
  have ball0 : sqDist v0 (site 1) ≤ radius^2 := by norm_num [sqDist,v0,site,radius]
  have ball1 : sqDist v1 (site 1) ≤ radius^2 := by norm_num [sqDist,v1,site,radius]
  have ball2 : sqDist v2 (site 1) ≤ radius^2 := by norm_num [sqDist,v2,site,radius]
  exact triangle v0 v1 v2 _ _ _ (by norm_num [turn,v0,v1,v2])
      side1 side2 side0 ball0 ball1 ball2

private theorem cell2 (p : Point) (h : Cell site radius 2 p) :
    sqDist p (site 2) ≤ radius^2 := by
  let v0 : Point := (-1028546565199590430274213/1028546572414000000000000, 0)
  let v1 : Point := (-15630812432888759158831/547554788937000000000000, 0)
  let v2 : Point := (376482818098336942709610441334873/8778153753084929396836550000000000, 37322116879428437818828883757807811/175563075061698587936731000000000000)
  let v3 : Point := (-154853974936231740428941535215838119/479817090771445382729170000000000000, 227070850229940468159999535160640983/239908545385722691364585000000000000)
  have side0 : 0 ≤ turn v0 v1 p := by
    have he := h.2 (3:Fin 5)
    norm_num [site,radius,score,turn,v0,v1] at he ⊢
    linarith only [he]
  have side1 : 0 ≤ turn v1 v2 p := by
    have he := h.2 (0:Fin 5)
    norm_num [site,radius,score,turn,v1,v2] at he ⊢
    linarith only [he]
  have side2 : 0 ≤ turn v2 v3 p := by
    have he := h.2 (1:Fin 5)
    norm_num [site,radius,score,turn,v2,v3] at he ⊢
    linarith only [he]
  have side3 : 0 ≤ turn v3 v0 p := by
    have he := h.1 (2:Fin 5)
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

private theorem cells (i : Fin 5) (p : Point) (h : Cell site radius i p) :
    sqDist p (site i) ≤ radius^2 := by
  fin_cases i
  · exact cell0 p h
  · exact cell1 p h
  · exact cell2 p h
  · change sqDist p (site 3) ≤ radius^2
    rw [← dist_flip 3 p]
    exact cell2 (mirror p) (cell_flip (i := 3) h)
  · change sqDist p (site 4) ≤ radius^2
    rw [← dist_flip 4 p]
    exact cell1 (mirror p) (cell_flip (i := 4) h)

public theorem upper : DiskCovering.RadicalUpperBound 5 [(60938287,1)] 100000000 := by
  simpa [DiskCovering.RadicalUpperBound,radical,radius] using
    cover site radius (by norm_num [radius]) cells

end LeapsInBounds.Proofs.DiskCoveringFive
