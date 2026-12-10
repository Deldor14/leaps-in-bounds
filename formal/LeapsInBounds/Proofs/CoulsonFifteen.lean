module

public import LeapsInBounds.Statements.ChromaticNumberSpace
import Mathlib.Tactic

/-!
# Coulson's fifteen-coloring of three-space

D. Coulson, *A 15-colouring of 3-space omitting distance one*, Discrete
Mathematics 256 (2002), §5. We use his lattice with spacings 2, 3 and 3
and its index-15 sublattice. The rational distance 47/10 lies in his
excluded interval. At this distance one pair of parallel cell facets
suffices to separate the nearest translates of any color.
-/

namespace LeapsInBounds.Proofs.CoulsonFifteen

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private structure Site where
  a : ℤ
  b : ℤ
  c : ℤ
  parity : (a+b+c) % 2 = 0

private noncomputable def center (s : Site) : Space :=
  !₂[2*(s.a:ℝ), 3*(s.b:ℝ), 3*(s.c:ℝ)]

private lemma dist_sq (x y : Space) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  rw [Real.sq_sqrt (by positivity)]

/-- The parity condition is closed: the sum of the three integer indices
divided by two must again be an integer. -/
private lemma nearest (p : Space) :
    ∃ s : Site, ∀ t : Site, dist p (center s) ≤ dist p (center t) := by
  let I := Set.range ((↑) : ℤ → ℝ)
  let L : Set Space := ((fun x : Space => x 0 / 2) ⁻¹' I) ∩
    ((fun x : Space => x 1 / 3) ⁻¹' I) ∩ ((fun x : Space => x 2 / 3) ⁻¹' I) ∩
    ((fun x : Space => (x 0 / 2 + x 1 / 3 + x 2 / 3) / 2) ⁻¹' I)
  have closedI : IsClosed I := Real.isClosed_range_intCast
  have closedL : IsClosed L :=
    (((closedI.preimage (by fun_prop)).inter (closedI.preimage (by fun_prop))).inter
      (closedI.preimage (by fun_prop))).inter (closedI.preimage (by fun_prop))
  have mem (s : Site) : center s ∈ L := by
    refine ⟨⟨⟨⟨s.a, ?_⟩, ⟨s.b, ?_⟩⟩, ⟨s.c, ?_⟩⟩, ⟨(s.a+s.b+s.c)/2, ?_⟩⟩
    · simp [center]
    · simp [center]
    · simp [center]
    · change (((s.a+s.b+s.c)/2 : ℤ):ℝ) =
        (2*(s.a:ℝ)/2 + 3*(s.b:ℝ)/3 + 3*(s.c:ℝ)/3)/2
      have h : 2 * ((s.a+s.b+s.c)/2) = s.a+s.b+s.c := by have := s.parity; omega
      have h' := congrArg (fun z : ℤ => (z:ℝ)) h
      push_cast at h'
      linarith
  obtain ⟨v, hv, hdist⟩ := closedL.exists_infDist_eq_dist
    ⟨_, mem ⟨0, 0, 0, rfl⟩⟩ p
  obtain ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨c, hc⟩⟩, ⟨k, hk⟩⟩ := hv
  change (a:ℝ) = v 0 / 2 at ha
  change (b:ℝ) = v 1 / 3 at hb
  change (c:ℝ) = v 2 / 3 at hc
  change (k:ℝ) = (v 0 / 2 + v 1 / 3 + v 2 / 3) / 2 at hk
  have habc : a+b+c = 2*k := by exact_mod_cast (show (a:ℝ)+b+c = 2*k by linarith)
  let s : Site := ⟨a, b, c, by omega⟩
  have heq : center s = v := by
    ext i
    fin_cases i <;> simp [center, s] <;> linarith
  refine ⟨s, fun t => ?_⟩
  rw [heq, ← hdist]
  exact Metric.infDist_le_dist_of_mem (mem t)

private structure Facets (x y z : ℝ) : Prop where
  xcap : |x| ≤ 2
  xy : 2*|x| + 3*|y| ≤ 13/2
  xz : 2*|x| + 3*|z| ≤ 13/2
  yz : |y| + |z| ≤ 3

private lemma abs_pair {x y k : ℝ} (h₁ : x+y ≤ k) (h₂ : x-y ≤ k)
    (h₃ : -x+y ≤ k) (h₄ : -x-y ≤ k) : |x|+|y| ≤ k := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy] <;> linarith

private lemma nearest_facets (p : Space) (s : Site)
    (h : ∀ t : Site, dist p (center s) ≤ dist p (center t)) :
    Facets (p 0-center s 0) (p 1-center s 1) (p 2-center s 2) := by
  let X := p 0-center s 0
  let Y := p 1-center s 1
  let Z := p 2-center s 2
  have slab (a b c : ℤ) (hp : (a+b+c)%2 = 0) :
      2*(2*(a:ℝ)*X + 3*(b:ℝ)*Y + 3*(c:ℝ)*Z) ≤
      (2*(a:ℝ))^2 + (3*(b:ℝ))^2 + (3*(c:ℝ))^2 := by
    let t : Site := ⟨s.a+a, s.b+b, s.c+c, by have := s.parity; omega⟩
    have hd := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (h t)
    rw [dist_sq, dist_sq] at hd
    simp [X, Y, Z, center, t] at hd ⊢
    linarith only [hd]
  have x0 := slab 2 0 0 (by decide)
  have x1 := slab (-2) 0 0 (by decide)
  norm_num at x0 x1
  have xy0 := slab 1 1 0 (by decide)
  have xy1 := slab 1 (-1) 0 (by decide)
  have xy2 := slab (-1) 1 0 (by decide)
  have xy3 := slab (-1) (-1) 0 (by decide)
  norm_num at xy0 xy1 xy2 xy3
  have xz0 := slab 1 0 1 (by decide)
  have xz1 := slab 1 0 (-1) (by decide)
  have xz2 := slab (-1) 0 1 (by decide)
  have xz3 := slab (-1) 0 (-1) (by decide)
  norm_num at xz0 xz1 xz2 xz3
  have yz0 := slab 0 1 1 (by decide)
  have yz1 := slab 0 1 (-1) (by decide)
  have yz2 := slab 0 (-1) 1 (by decide)
  have yz3 := slab 0 (-1) (-1) (by decide)
  norm_num at yz0 yz1 yz2 yz3
  change Facets X Y Z
  constructor
  · rw [abs_le]; constructor <;> linarith only [x0, x1]
  · have hxy : |2*X|+|3*Y| ≤ 13/2 := by
      apply abs_pair <;> linarith only [xy0, xy1, xy2, xy3]
    simpa [abs_mul] using hxy
  · have hxz : |2*X|+|3*Z| ≤ 13/2 := by
      apply abs_pair <;> linarith only [xz0, xz1, xz2, xz3]
    simpa [abs_mul] using hxz
  · apply abs_pair <;> linarith only [yz0, yz1, yz2, yz3]

/-- On each side of the slice x = 1 the squared radius is bounded by a
convex quadratic in x. Its largest endpoint value is 11/2. -/
private lemma radius_sorted (x y z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (horder : y ≤ z)
    (hz' : 2*x+3*z ≤ 13/2) (hyz : y+z ≤ 3) :
    x^2+y^2+z^2 ≤ 11/2 := by
  let t := (13-4*x)/6
  have hzt : z ≤ t := by dsimp [t]; linarith
  by_cases h : x ≤ 1
  · have ht : 3/2 ≤ t := by dsimp [t]; linarith
    have bound : y^2+z^2 ≤ t^2+(3-t)^2 := by
      by_cases hsmall : z ≤ 3/2
      · have hy' := (sq_le_sq₀ hy (by norm_num : (0:ℝ) ≤ 3/2)).mpr (horder.trans hsmall)
        have hz'' := (sq_le_sq₀ hz (by norm_num : (0:ℝ) ≤ 3/2)).mpr hsmall
        nlinarith [sq_nonneg (t-3/2)]
      · have hy' := (sq_le_sq₀ hy (by linarith : 0 ≤ 3-z)).mpr (by linarith : y ≤ 3-z)
        nlinarith [mul_nonneg (sub_nonneg.mpr hzt) (show 0 ≤ t+z-3 by linarith)]
    dsimp [t] at bound
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  · have ht : 0 ≤ t := hz.trans hzt
    have hy' := (sq_le_sq₀ hy ht).mpr (horder.trans hzt)
    have hz'' := (sq_le_sq₀ hz ht).mpr hzt
    dsimp [t] at hy' hz''
    nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (sub_nonneg.mpr hx')]

private lemma radius {x y z : ℝ} (f : Facets x y z) : x^2+y^2+z^2 ≤ 11/2 := by
  rcases le_total |y| |z| with h | h
  · simpa only [sq_abs] using radius_sorted |x| |y| |z| (abs_nonneg _) f.xcap
      (abs_nonneg _) (abs_nonneg _) h f.xz f.yz
  · have he := radius_sorted |x| |z| |y| (abs_nonneg _) f.xcap
      (abs_nonneg _) (abs_nonneg _) h f.xy (by linarith [f.yz])
    simpa only [sq_abs, add_right_comm] using he

private def color (s : Site) : Fin 15 :=
  ⟨((5*s.a+3*s.b-6*s.c)%15).toNat, by omega⟩

/-- Among equal-color displacements of squared length below 89, every
nonzero one has first coordinate of magnitude six and another such coordinate. -/
private lemma short_vectors (a b c : ℤ) (hp : (a+b+c)%2 = 0)
    (hc : (5*a+3*b-6*c)%15 = 0) (hn : 4*a^2+9*b^2+9*c^2 < 89) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (|a| = 3 ∧ (|b| = 2 ∨ |c| = 2)) := by
  have ha : -4 ≤ a ∧ a ≤ 4 := by
    constructor <;> by_contra! h
    · have : a ≤ -5 := by omega
      nlinarith [sq_nonneg (a+5), sq_nonneg b, sq_nonneg c]
    · have : 5 ≤ a := by omega
      nlinarith [sq_nonneg (a-5), sq_nonneg b, sq_nonneg c]
  have bounds (n : ℤ) (h : 9*n^2 < 89) : -3 ≤ n ∧ n ≤ 3 := by
    constructor <;> by_contra! hh
    · have : n ≤ -4 := by omega
      nlinarith [sq_nonneg (n+4)]
    · have : 4 ≤ n := by omega
      nlinarith [sq_nonneg (n-4)]
  have hb := bounds b (by nlinarith [sq_nonneg a, sq_nonneg c])
  have hc' := bounds c (by nlinarith [sq_nonneg a, sq_nonneg b])
  have table : ∀ i : Fin 9, ∀ j k : Fin 7,
      let a := (i.val:ℤ)-4
      let b := (j.val:ℤ)-3
      let c := (k.val:ℤ)-3
      (a+b+c)%2 = 0 → (5*a+3*b-6*c)%15 = 0 → 4*a^2+9*b^2+9*c^2 < 89 →
      (a = 0 ∧ b = 0 ∧ c = 0) ∨ (|a| = 3 ∧ (|b| = 2 ∨ |c| = 2)) := by decide
  have q := table ⟨(a+4).toNat, by omega⟩ ⟨(b+3).toNat, by omega⟩
    ⟨(c+3).toNat, by omega⟩
  dsimp at q
  rw [show (↑(a+4).toNat : ℤ)-4 = a by omega,
    show (↑(b+3).toNat : ℤ)-3 = b by omega,
    show (↑(c+3).toNat : ℤ)-3 = c by omega] at q
  exact q hp hc hn

private lemma center_gap (u x y v : ℝ) :
    |u-v| ≤ |x-u|+|x-y|+|y-v| := by
  rw [abs_sub_comm x u]
  linarith [abs_sub_le u x y, abs_sub_le u y v]

private lemma gap_contradiction {x y x' y' u v u' v' : ℝ}
    (hx : 2*|x-u|+3*|y-v| ≤ 13/2) (hy : 2*|x'-u'|+3*|y'-v'| ≤ 13/2)
    (h₁ : |u-u'| = 6) (h₂ : |v-v'| = 6) (hshort : 2*|x-x'|+3*|y-y'| < 17) : False := by
  linarith [center_gap u x x' u', center_gap v y y' v']

private lemma pair_short (x y z : ℝ) (h : x^2+y^2+z^2 = (47/10:ℝ)^2) :
    2*|x|+3*|y| < 17 := by
  have hcs : (2*|x|+3*|y|)^2 ≤ 13*(x^2+y^2+z^2) := by
    nlinarith [sq_nonneg (3*|x|-2*|y|), sq_abs x, sq_abs y, sq_nonneg z]
  by_contra! hbad
  nlinarith [sq_nonneg (2*|x|+3*|y|-17)]

private lemma six {a b k : ℤ} {m : ℝ} (h : |a-b| = k) (hm : 0 ≤ m)
    (hk : m*(k:ℝ) = 6) : |m*a-m*b| = 6 := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hm]
  have hz := congrArg (fun z : ℤ => (z:ℝ)) h
  push_cast at hz
  rw [hz, hk]

private lemma excluded (x y : Space) (s t : Site) (hxy : dist x y = 47/10)
    (hs : ∀ u : Site, dist x (center s) ≤ dist x (center u))
    (ht : ∀ u : Site, dist y (center t) ≤ dist y (center u)) : color s ≠ color t := by
  intro hcolor
  have fx := nearest_facets x s hs
  have fy := nearest_facets y t ht
  have near (p : Space) (v : Site)
      (f : Facets (p 0-center v 0) (p 1-center v 1) (p 2-center v 2)) :
      dist p (center v) < 47/20 := by
    apply (sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 47/20)).mp
    rw [dist_sq]
    linarith [radius f]
  have hs' := near _ _ fx
  have ht' := near _ _ fy
  have hc : dist (center s) (center t) < 47/5 := by
    linarith [dist_triangle (center s) x (center t), dist_triangle x y (center t),
      dist_comm x (center s)]
  have hc2 := (sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 47/5)).mpr hc
  rw [dist_sq] at hc2
  simp [center] at hc2
  have hn : 4*(s.a-t.a)^2+9*(s.b-t.b)^2+9*(s.c-t.c)^2 < 89 := by
    exact_mod_cast (show 4*((s.a:ℝ)-t.a)^2+9*((s.b:ℝ)-t.b)^2+9*((s.c:ℝ)-t.c)^2 < 89 by
      nlinarith only [hc2])
  have he := congrArg Fin.val hcolor
  change ((5*s.a+3*s.b-6*s.c)%15).toNat = ((5*t.a+3*t.b-6*t.c)%15).toNat at he
  rcases short_vectors _ _ _ (by have := s.parity; have := t.parity; omega)
      (by omega) hn with ⟨ha,hb,hc'⟩ | ⟨ha,hor⟩
  · have eq : center s = center t := by
      simp [center, sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_eq_zero.mp hc']
    rw [eq] at hs'
    linarith [dist_triangle x (center t) y, dist_comm y (center t)]
  · have dx : |center s 0-center t 0| = 6 := six ha (by norm_num) (by norm_num)
    have hh := dist_sq x y
    rw [hxy] at hh
    rcases hor with hb | hc'
    · have dy : |center s 1-center t 1| = 6 := six hb (by norm_num) (by norm_num)
      exact gap_contradiction fx.xy fy.xy dx dy (pair_short _ _ _ hh.symm)
    · have dz : |center s 2-center t 2| = 6 := six hc' (by norm_num) (by norm_num)
      exact gap_contradiction fx.xz fy.xz dx dz
        (pair_short _ _ (x 1 - y 1) (by linarith only [hh]))

public theorem upper : ChromaticNumberSpace.UpperBound 3 15 := by
  classical
  choose nearestSite minimal using nearest
  let scale : ℝ := 47/10
  refine ⟨fun x => color (nearestSite (scale • x)), ?_⟩
  intro x y hxy
  apply excluded _ _ _ _ _ (minimal _) (minimal _)
  rw [dist_smul₀, hxy]
  norm_num [scale, Real.norm_eq_abs]

end LeapsInBounds.Proofs.CoulsonFifteen
