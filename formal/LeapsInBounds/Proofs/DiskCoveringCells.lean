module

public import LeapsInBounds.Statements.DiskCovering
import Mathlib.Tactic

/-! # A polygon certificate for covering a disk

Write the squared distance to a site as the squared norm minus an affine
score. If a point in the unit disk is uncovered, its score at every site
is at most one minus the squared covering radius. A site with maximal
score is nearest. Its part of this intersection is a polygon defined
entirely by affine inequalities, including when the sites are rational.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.DiskCoveringCells

abbrev Point := ℝ × ℝ

def sqDist (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

def score (q p : Point) : ℝ := 2*(q.1*p.1+q.2*p.2)-q.1^2-q.2^2

def turn (a b p : Point) : ℝ := (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)

private theorem dist_nonnegative (p q : Point) : 0 ≤ sqDist p q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- A triangle whose vertices lie in a disk lies in that disk. The three
oriented areas are its unnormalized barycentric weights. -/
theorem triangle (a b c o p : Point) (r : ℝ) (det : 0 < turn a b c)
    (hu : 0 ≤ turn b c p) (hv : 0 ≤ turn c a p) (hw : 0 ≤ turn a b p)
    (ha : sqDist a o ≤ r^2) (hb : sqDist b o ≤ r^2) (hc : sqDist c o ≤ r^2) :
    sqDist p o ≤ r^2 := by
  have identity : turn a b c*(sqDist p o-r^2) =
      turn b c p*(sqDist a o-r^2) + turn c a p*(sqDist b o-r^2) +
      turn a b p*(sqDist c o-r^2) -
      (turn b c p*sqDist a p + turn c a p*sqDist b p + turn a b p*sqDist c p) := by
    simp only [turn,sqDist]
    ring
  by_contra! h
  have pos := mul_pos det (sub_pos.mpr h)
  rw [identity] at pos
  linarith only [pos,mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr ha),
    mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr hb),
    mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hc),
    mul_nonneg hu (dist_nonnegative a p),mul_nonneg hv (dist_nonnegative b p),
    mul_nonneg hw (dist_nonnegative c p)]

theorem turn_swap (a b p : Point) : turn b a p = -turn a b p := by
  simp only [turn]
  ring

def Cell {n : ℕ} (site : Fin n → Point) (r : ℝ) (i : Fin n) (p : Point) : Prop :=
  (∀ j,score (site j) p ≤ 1-r^2) ∧ ∀ j,score (site j) p ≤ score (site i) p

def mirror (p : Point) : Point := (p.1,-p.2)

/-- In a reflection-symmetric configuration, reflection preserves the clipped cells. -/
theorem reflect_cell {n : ℕ} {site : Fin n → Point} {flip : Fin n → Fin n} {r : ℝ}
    (invol : ∀ i,flip (flip i)=i) (sites : ∀ i,site (flip i)=mirror (site i))
    {i p} (h : Cell site r i p) : Cell site r (flip i) (mirror p) := by
  have eq (j) : score (site j) (mirror p) = score (site (flip j)) p := by
    rw [sites]
    simp only [mirror,score]
    ring
  exact ⟨fun j => (eq j) ▸ h.1 (flip j),fun j => by
    rw [eq,eq,invol]
    exact h.2 (flip j)⟩

theorem reflect_sqDist {n : ℕ} {site : Fin n → Point} {flip : Fin n → Fin n}
    (sites : ∀ i,site (flip i)=mirror (site i)) (i : Fin n) (p : Point) :
    sqDist (mirror p) (site (flip i)) = sqDist p (site i) := by
  rw [sites]
  simp only [sqDist,mirror]
  ring

def asPlane (q : Point) : DiskCovering.Plane := !₂[q.1,q.2]

private theorem dist_sq (p : DiskCovering.Plane) (q : Point) :
    dist p (asPlane q)^2 = sqDist (p 0,p 1) q := by
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs]
  rw [Real.sq_sqrt (by positivity)]
  rfl

/-- It suffices to check a squared-radius bound on each clipped nearest-site cell. -/
theorem cover {n : ℕ} [NeZero n] (site : Fin n → Point) (r : ℝ) (hr : 0 ≤ r)
    (cells : ∀ i p,Cell site r i p → sqDist p (site i) ≤ r^2) :
    DiskCovering.UpperBound n r := by
  refine ⟨fun i => asPlane (site i),fun p hp => ?_⟩
  let z : Point := (p 0,p 1)
  have identity (q : Point) : sqDist z q = sqDist z (0,0) - score q z := by
    simp only [sqDist,score]; ring
  have zero : asPlane (0,0) = 0 := by ext k; fin_cases k <;> rfl
  have norm : sqDist z (0,0) ≤ 1 := by
    change dist p 0 ≤ 1 at hp
    have hh := (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr hp
    simpa [z,← dist_sq,zero] using hh
  suffices hh : ∃ i,sqDist z (site i) ≤ r^2 by
    obtain ⟨i,hi⟩ := hh
    exact Set.mem_iUnion.mpr ⟨i,(sq_le_sq₀ dist_nonneg hr).mp ((dist_sq p (site i)) ▸ hi)⟩
  by_contra! fail
  obtain ⟨i,_,best⟩ := Finset.univ.exists_max_image (fun j => score (site j) z) Finset.univ_nonempty
  have cap (j) : score (site j) z ≤ 1-r^2 := by
    have far := fail j
    rw [identity] at far
    linarith
  exact (not_lt_of_ge (cells i z ⟨cap,fun j => best j (Finset.mem_univ _)⟩)) (fail i)

end LeapsInBounds.Proofs.DiskCoveringCells
