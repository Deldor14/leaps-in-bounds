module

public import LeapsInBounds.Proofs.HeilbronnHull
import Mathlib.Tactic

/-!
# Four points in a triangle

If one point lies inside the hull of the other three, the triangulation bound
already on main gives one third of the containing area. For four points in
convex position we prove the stronger bound of one quarter. In cyclic order,
move each vertex away from the opposite one until it reaches the boundary.
This increases or preserves all four triangle areas. The boundary calculation
uses the three barycentric side labels and the inequality s(1−s) ≤ 1/4.

The unit simplex in the official definition has area 1/2, so the two absolute
area bounds in this module are 1/6 and 1/8.
-/
namespace LeapsInBounds.Proofs.HeilbronnTriangleFour
open LeapsInBounds
open LeapsInBounds.Heilbronn

/-- Four points whose hull has three vertices satisfy the sharp bound, by the
triangulation estimate already on main. The reference triangle has area 1/2. -/
private theorem triangular_hull (x : Fin 4 → Plane) (b : ℝ) (hs : IsSpread unitTriangle b x)
    (hh : Proofs.HeilbronnHull.hullCount x = 3) : b ≤ 1 / 6 := by
  rcases le_or_gt b 0 with hb | hb
  · linarith
  · have h := (Proofs.HeilbronnHull.Heilbronn.triangle_le_hull (n := 4) (by decide) hb
        (x := x) hs).2.2.1
    rw [hh] at h
    norm_num at h ⊢
    linarith

private noncomputable def pt (x y : ℝ) : Plane := !₂[x,y]
@[simp] private theorem pt_x (x y : ℝ) : pt x y 0 = x := rfl
@[simp] private theorem pt_y (x y : ℝ) : pt x y 1 = y := rfl

private theorem peak (s : ℝ) : s * (1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]

/-- Two points on the base, one on the left side, one on the sloping side.
Some triple spans at most one quarter of the area of the containing triangle. -/
private theorem three_sides {u v r s b : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hPQR : b ≤ area (pt u 0) (pt v 0) (pt 0 r))
    (hPQS : b ≤ area (pt u 0) (pt v 0) (pt (1-s) s))
    (hPRS : b ≤ area (pt u 0) (pt 0 r) (pt (1-s) s))
    (hQRS : b ≤ area (pt v 0) (pt 0 r) (pt (1-s) s)) : b ≤ 1/8 := by
  have det (t : ℝ) : (0-t)*s - (1-s-t)*r = -(r*(1-s-t)+t*s) := by ring
  have nonneg (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ r*(1-s-t)+t*s := by
    rcases le_total s r with h | h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h),
        mul_nonneg hs (sub_nonneg.mpr hr')]
    · nlinarith only [mul_nonneg ht (sub_nonneg.mpr h), mul_nonneg hr (sub_nonneg.mpr hs')]
  simp only [area, pt_x, pt_y, sub_zero, sub_self, mul_zero, sub_zero,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr huv) hr),
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr huv) hs)] at hPQR hPQS
  simp only [area, pt_x, pt_y, sub_zero, det, abs_neg, abs_of_nonneg (nonneg u hu (huv.trans hv)),
    abs_of_nonneg (nonneg v (hu.trans huv) hv)] at hPRS hQRS
  rcases le_total s r with h | h
  · by_cases hv' : v ≤ 1-s
    · nlinarith only [hPQS, peak s, mul_nonneg hs (sub_nonneg.mpr hv'), mul_nonneg hu hs]
    · nlinarith only [hQRS, peak s, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_of_not_ge hv'))]
  · by_cases hu' : u ≤ r
    · nlinarith only [hPRS, peak r, mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr h)]
    · nlinarith only [hPQR, peak r, mul_nonneg hr (sub_nonneg.mpr (le_of_not_ge hu')),
        mul_nonneg hr (sub_nonneg.mpr hv)]

/-- Two points on each of two adjoining sides. -/
private theorem two_sides {u v r s b : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1)
    (hPQR : b ≤ area (pt u 0) (pt v 0) (pt 0 r))
    (hPRS : b ≤ area (pt u 0) (pt 0 r) (pt 0 s)) : b ≤ 1/8 := by
  have eq : (0-u)*s-(0-u)*r = -(u*(s-r)) := by ring
  simp only [area, pt_x, pt_y, sub_zero, sub_self, mul_zero, sub_zero, eq, abs_neg,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr huv) hr),
    abs_of_nonneg (mul_nonneg hu (sub_nonneg.mpr hrs))] at hPQR hPRS
  rcases le_total u r with h | h
  · nlinarith only [hPRS, peak r, mul_nonneg hu (sub_nonneg.mpr hs),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hrs.trans hs))]
  · nlinarith only [hPQR, peak r, mul_nonneg hr (sub_nonneg.mpr h),
      mul_nonneg hr (sub_nonneg.mpr hv)]

open LeapsInBounds.Proofs.HeilbronnHull (orient orient_def Point2D)

private def side (p : Plane) (i : Fin 3) : ℝ := ![p 0,p 1,1-p 0-p 1] i
private def Boundary (p : Plane) := ∃ i, side p i = 0

private theorem inside_iff (p : Plane) : p ∈ unitTriangle ↔ ∀ i, 0 ≤ side p i := by
  constructor
  · rintro ⟨hx,hy,hxy⟩ i
    fin_cases i <;> simp [side] <;> linarith
  · intro h
    have hz := h 2
    exact ⟨h 0,h 1,by change 0 ≤ 1 - p 0 - p 1 at hz; linarith⟩

private def ray (c a : Plane) (t : ℝ) : Plane := (1-t) • c + t • a

private theorem side_ray (c a : Plane) (t : ℝ) (i : Fin 3) :
    side (ray c a t) i = side c i + t * (side a i - side c i) := by
  fin_cases i <;> simp [side, ray, PiLp.add_apply, PiLp.smul_apply] <;> ring

/-- Extending the ray from one point through a distinct point of the simplex
until its first vanishing barycentric coordinate. -/
private theorem ray_to_boundary (a c : Plane) (ha : a ∈ unitTriangle) (hc : c ∈ unitTriangle)
    (hne : a ≠ c) : ∃ t : ℝ, 1 ≤ t ∧ ray c a t ∈ unitTriangle ∧ Boundary (ray c a t) := by
  classical
  let D := Finset.univ.filter fun i => side a i < side c i
  have hex : D.Nonempty := by
    by_contra hn
    have h (i : Fin 3) : side c i ≤ side a i := le_of_not_gt fun hi =>
      hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hx := h 0
    have hy := h 1
    have hz := h 2
    change c 0 ≤ a 0 at hx
    change c 1 ≤ a 1 at hy
    change 1 - c 0 - c 1 ≤ 1 - a 0 - a 1 at hz
    exact hne (Point2D.ext (by change a 0 = c 0; linarith) (by change a 1 = c 1; linarith))
  let bound (i : Fin 3) := side c i / (side c i - side a i)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image D bound hex
  have hd : 0 < side c i-side a i := sub_pos.mpr (Finset.mem_filter.mp hi).2
  have hh : 1 ≤ bound i := (le_div_iff₀ hd).mpr (by linarith [(inside_iff a).mp ha i])
  refine ⟨bound i,hh,(inside_iff _).mpr ?_,i,?_⟩
  · intro j
    rw [side_ray]
    by_cases hj : side a j < side c j
    · have h' := (le_div_iff₀ (sub_pos.mpr hj)).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
      linarith only [h']
    · exact add_nonneg ((inside_iff c).mp hc j)
        (mul_nonneg (by linarith) (sub_nonneg.mpr (le_of_not_gt hj)))
  · rw [side_ray]
    dsimp [bound]
    field_simp
    ring

private def Large (m : ℝ) (a b c d : Plane) :=
  m ≤ orient a b c ∧ m ≤ orient a b d ∧ m ≤ orient a c d ∧ m ≤ orient b c d

private theorem rotate {m : ℝ} {a b c d : Plane} (h : Large m a b c d) : Large m b c d a := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  exact ⟨h₄, (Proofs.HeilbronnHull.orient_rotate _ _ _).trans_ge h₁,
    (Proofs.HeilbronnHull.orient_rotate _ _ _).trans_ge h₂,
    (Proofs.HeilbronnHull.orient_rotate _ _ _).trans_ge h₃⟩

/-- Pushing one vertex away from the opposite vertex in a positively oriented
convex quadrilateral cannot decrease any of the four triangle areas. -/
private theorem extend_large {m : ℝ} (hm : 0 ≤ m) {a b c d : Plane} (h : Large m a b c d)
    {t : ℝ} (ht : 1 ≤ t) : Large m (ray c a t) b c d := by
  obtain ⟨hx,hy,hz,hw⟩ := h
  have aff (p q : Plane) : orient (ray c a t) p q =
      (1-t)*orient c p q + t*orient a p q := by
    rw [← Proofs.HeilbronnHull.orient_rotate (ray c a t) p q]
    rw [ray, Proofs.HeilbronnHull.orient_lineMap, Proofs.HeilbronnHull.orient_rotate c p q,
      Proofs.HeilbronnHull.orient_rotate a p q]
  have rev : orient c b d = -orient b c d := Proofs.HeilbronnHull.orient_swap₁₂ _ _ _
  refine ⟨?_,?_,?_,hw⟩
  · rw [aff]; simp only [Proofs.HeilbronnHull.orient_self₁₃, mul_zero, zero_add]
    nlinarith only [hx, mul_nonneg (sub_nonneg.mpr ht) (hm.trans hx)]
  · rw [aff, rev]
    nlinarith only [hy, mul_nonneg (sub_nonneg.mpr ht) (hm.trans hy),
      mul_nonneg (sub_nonneg.mpr ht) (hm.trans hw)]
  · rw [aff]; simp only [Proofs.HeilbronnHull.orient_self₁₂, mul_zero, zero_add]
    nlinarith only [hz, mul_nonneg (sub_nonneg.mpr ht) (hm.trans hz)]

private theorem push_one {m : ℝ} (hm : 0 < m) {a b c d : Plane}
    (ha : a ∈ unitTriangle) (hc : c ∈ unitTriangle) (h : Large m a b c d) :
    ∃ a', a' ∈ unitTriangle ∧ Boundary a' ∧ Large m a' b c d := by
  have hne : a ≠ c := by
    rintro rfl
    have hz := h.1
    rw [Proofs.HeilbronnHull.orient_self₁₃] at hz
    linarith
  obtain ⟨t,ht,hin,hb⟩ := ray_to_boundary a c ha hc hne
  exact ⟨_,hin,hb,extend_large hm.le h ht⟩

private theorem push_four {m : ℝ} (hm : 0 < m) {a b c d : Plane}
    (ha : a ∈ unitTriangle) (hb : b ∈ unitTriangle) (hc : c ∈ unitTriangle) (hd : d ∈ unitTriangle)
    (h : Large m a b c d) : ∃ A B C D : Plane,
      (A ∈ unitTriangle ∧ Boundary A) ∧ (B ∈ unitTriangle ∧ Boundary B) ∧
      (C ∈ unitTriangle ∧ Boundary C) ∧ (D ∈ unitTriangle ∧ Boundary D) ∧ Large m A B C D := by
  obtain ⟨A,hA,bA,h₁⟩ := push_one hm ha hc h
  obtain ⟨B,hB,bB,h₂⟩ := push_one hm hb hd (rotate h₁)
  obtain ⟨C,hC,bC,h₃⟩ := push_one hm hc hA (rotate h₂)
  obtain ⟨D,hD,bD,h₄⟩ := push_one hm hd hB (rotate h₃)
  exact ⟨A,B,C,D,⟨hA,bA⟩,⟨hB,bB⟩,⟨hC,bC⟩,⟨hD,bD⟩,rotate h₄⟩

private def perm (k : Fin 6) : Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] k

/-- Barycentric coordinate permutations are area-preserving triangle symmetries. -/
private noncomputable def symmetry (s : Fin 6) (p : Plane) := pt (side p (perm s 0)) (side p (perm s 1))

private theorem side_symmetry (s : Fin 6) (p : Plane) (i : Fin 3) :
    side (symmetry s p) i = side p (perm s i) := by
  fin_cases i <;> fin_cases s <;> simp [side,symmetry,perm] <;> ring

private theorem area_symmetry (s : Fin 6) (a b c : Plane) :
    area (symmetry s a) (symmetry s b) (symmetry s c) = area a b c := by
  unfold area
  congr 1
  apply abs_eq_abs.mpr
  fin_cases s <;> simp [symmetry,perm,side] <;> first | (left; ring1) | (right; ring1)

private theorem area_orient (a b c : Plane) : area a b c = |orient a b c| / 2 :=
  Proofs.HeilbronnHull.heilbronnArea_eq_orient _ _ _

private theorem area_cycle (a b c : Plane) : area b c a = area a b c := by
  simp only [area_orient, Proofs.HeilbronnHull.orient_rotate a b c]

private theorem area_swap (a b c : Plane) : area a c b = area a b c := by
  simp only [area_orient, Proofs.HeilbronnHull.orient_swap₂₃ a b c, abs_neg]

private def Four (m : ℝ) (a b c d : Plane) := m ≤ area a b c ∧ m ≤ area a b d ∧
  m ≤ area a c d ∧ m ≤ area b c d

private theorem swap_first {m : ℝ} {a b c d : Plane} (h : Four m a b c d) : Four m b a c d := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have swap (p q r : Plane) : area q p r = area p q r := by
    simp only [area_orient, Proofs.HeilbronnHull.orient_swap₁₂ p q r, abs_neg]
  exact ⟨(swap _ _ _).trans_ge h₁,(swap _ _ _).trans_ge h₂,h₄,h₃⟩

private theorem swap_last {m : ℝ} {a b c d : Plane} (h : Four m a b c d) : Four m a b d c :=
  ⟨h.2.1,h.1,(area_swap _ _ _).trans_ge h.2.2.1,(area_swap _ _ _).trans_ge h.2.2.2⟩

private theorem sorted_base {u v r s b : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (Four b (pt u 0) (pt v 0) (pt 0 r) (pt 0 s) →
      b ≤ 1/8) ∧ (Four b (pt u 0) (pt v 0) (pt 0 r) (pt (1-s) s) → b ≤ 1/8) := by
  have two {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
      (H : Four b (pt x 0) (pt y 0) (pt 0 r) (pt 0 s)) : b ≤ 1/8 := by
    rcases le_total r s with h | h
    · exact two_sides hx hxy hy hr h hs' H.1 H.2.2.1
    · have h' := swap_last H
      exact two_sides hx hxy hy hs h hr' h'.1 h'.2.2.1
  have three {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
      (H : Four b (pt x 0) (pt y 0) (pt 0 r) (pt (1-s) s)) : b ≤ 1/8 :=
    three_sides hx hxy hy hr hr' hs hs' H.1 H.2.1 H.2.2.1 H.2.2.2
  rcases le_total u v with h | h
  · exact ⟨two hu h hv',three hu h hv'⟩
  · exact ⟨fun H => two hv h hu' (swap_first H),fun H => three hv h hu' (swap_first H)⟩

private theorem boundary_normal {m : ℝ} {P Q R S : Plane}
    (hP : P ∈ unitTriangle) (hQ : Q ∈ unitTriangle) (hR : R ∈ unitTriangle) (hS : S ∈ unitTriangle)
    (p : side P 1 = 0) (q : side Q 1 = 0)
    (config : side R 1 = 0 ∨ (side R 0 = 0 ∧ (side S 0 = 0 ∨ side S 2 = 0)))
    (h : Four m P Q R S) : m ≤ 1/8 := by
  have base {X : Plane} (hx : side X 1 = 0) : X = pt (X 0) 0 :=
    Point2D.ext rfl hx
  have left {X : Plane} (hx : side X 0 = 0) : X = pt 0 (X 1) :=
    Point2D.ext hx rfl
  have slope {X : Plane} (hx : side X 2 = 0) : X = pt (1-X 1) (X 1) := by
    refine Point2D.ext (p := X) (q := pt (1-X 1) (X 1)) ?_ rfl
    change 1-X 0-X 1 = 0 at hx
    change X 0 = 1-X 1
    linarith
  obtain ⟨p₀,p₁,p₂⟩ := hP
  obtain ⟨q₀,q₁,q₂⟩ := hQ
  obtain ⟨r₀,r₁,r₂⟩ := hR
  obtain ⟨s₀,s₁,s₂⟩ := hS
  have bounds := sorted_base (b := m) p₀ (by linarith) q₀ (by linarith)
      r₁ (by linarith) s₁ (by linarith)
  rcases config with own | ⟨rr,ss | ss⟩
  · have h' := h.1
    rw [base p,base q,base own] at h'
    simp [area] at h'
    linarith
  · exact bounds.1 (by simpa only [← base p, ← base q, ← left rr, ← left ss] using h)
  · exact bounds.2 (by simpa only [← base p, ← base q, ← left rr, ← slope ss] using h)

/-- The four chosen side labels force either three on one side, a 2+2 split,
or a 2+1+1 split, up to vertex order and barycentric coordinate permutation. -/
private theorem four_labels : ∀ c : Fin 4 → Fin 3, ∃ (i j k l : Fin 4) (s : Fin 6),
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    c i = perm s 1 ∧ c j = perm s 1 ∧
    (c k = perm s 1 ∨ (c k = perm s 0 ∧ (c l = perm s 0 ∨ c l = perm s 2))) := by
  decide +kernel

private theorem boundary_bound {m : ℝ} (x : Fin 4 → Plane) (hx : IsSpread unitTriangle m x)
    (hb : ∀ i, Boundary (x i)) : m ≤ 1/8 := by
  choose c hc using hb
  obtain ⟨i,j,k,l,s,hij,hik,hil,hjk,hjl,hkl,hi,hj,hs⟩ := four_labels c
  let y (a : Fin 4) := symmetry s (x a)
  have mem (a) : y a ∈ unitTriangle := (inside_iff _).mpr fun t =>
    side_symmetry s (x a) t ▸ ((inside_iff _).mp (hx.1 a) (perm s t))
  have side0 (a t) (h : c a = perm s t) : side (y a) t = 0 := by
    dsimp only [y]; rw [side_symmetry,← h]; exact hc a
  have harea (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      m ≤ area (y a) (y b) (y c) := by
    dsimp only [y]; rw [area_symmetry]; exact hx.2 _ _ _ hab hbc hac
  apply boundary_normal (mem i) (mem j) (mem k) (mem l) (side0 _ _ hi) (side0 _ _ hj) _
    ⟨harea _ _ _ hij hik hjk, harea _ _ _ hij hil hjl,
      harea _ _ _ hik hil hkl, harea _ _ _ hjk hjl hkl⟩
  rcases hs with h | ⟨h,h' | h'⟩
  · exact Or.inl (side0 _ _ h)
  · exact Or.inr ⟨side0 _ _ h, Or.inl (side0 _ _ h')⟩
  · exact Or.inr ⟨side0 _ _ h, Or.inr (side0 _ _ h')⟩

private theorem convex_boundary_bound {m : ℝ} (hm : 0 < m) {a b c d : Plane}
    (ha : a ∈ unitTriangle) (hb : b ∈ unitTriangle) (hc : c ∈ unitTriangle) (hd : d ∈ unitTriangle)
    (h : Large (2*m) a b c d) : m ≤ 1/8 := by
  obtain ⟨A,B,C,D,hA,hB,hC,hD,g⟩ := push_four (by linarith : 0 < 2*m) ha hb hc hd h
  let x : Fin 4 → Plane := ![A,B,C,D]
  have low {P Q R : Plane} (t : 2*m ≤ orient P Q R) : m ≤ area P Q R := by
    rw [area_orient,abs_of_pos (by linarith : 0 < orient P Q R)]
    linarith
  have increasing {i j k : Fin 4} (ij : i < j) (jk : j < k) : m ≤ area (x i) (x j) (x k) := by
    have choices : ∀ i j k : Fin 4, i < j → j < k →
        (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=1 ∧ k=3) ∨ (i=0 ∧ j=2 ∧ k=3) ∨ (i=1 ∧ j=2 ∧ k=3) := by decide
    rcases choices i j k ij jk with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact low g.1
    · exact low g.2.1
    · exact low g.2.2.1
    · exact low g.2.2.2
  have cy {P Q R : Plane} (h : m ≤ area P Q R) : m ≤ area Q R P := (area_cycle _ _ _).trans_ge h
  have sw {P Q R : Plane} (h : m ≤ area P Q R) : m ≤ area P R Q := (area_swap _ _ _).trans_ge h
  apply boundary_bound x
  · constructor
    · intro i
      fin_cases i <;> first | exact hA.1 | exact hB.1 | exact hC.1 | exact hD.1
    · intro i j k hij hjk hik
      rcases lt_or_gt_of_ne hij with h₁ | h₁
      · rcases lt_or_gt_of_ne hjk with h₂ | h₂
        · exact increasing h₁ h₂
        · rcases lt_or_gt_of_ne hik with h₃ | h₃
          · exact sw (increasing h₃ h₂)
          · exact cy (increasing h₃ h₁)
      · rcases lt_or_gt_of_ne hik with h₂ | h₂
        · exact cy (cy (sw (increasing h₁ h₂)))
        · rcases lt_or_gt_of_ne hjk with h₃ | h₃
          · exact cy (cy (increasing h₃ h₂))
          · exact sw (cy (cy (increasing h₃ h₁)))
  · intro i
    fin_cases i <;> first | exact hA.2 | exact hB.2 | exact hC.2 | exact hD.2

/-- Four points appearing in strictly convex order already force a triangle
of absolute area at most 1/8, irrespective of how many other points are present. -/
public theorem convex_subset_upper {n : ℕ} {b : ℝ} {x : Fin n → Plane}
    (hs : IsSpread unitTriangle b x) (v : Fin 4 ↪ Fin n)
    (hseq : Proofs.HeilbronnHull.StrictlyConvexSeq (x ∘ v)) : b ≤ 1/8 := by
  rcases le_or_gt b 0 with hb | hb
  · linarith
  have ord (i j k : Fin 4) (ij : i < j) (jk : j < k) :
      2*b ≤ orient (x (v i)) (x (v j)) (x (v k)) := by
    have pos := hseq i j k ij jk
    change 0 < orient (x (v i)) (x (v j)) (x (v k)) at pos
    have bound := hs.2 _ _ _ (v.injective.ne ij.ne) (v.injective.ne jk.ne) (v.injective.ne (ij.trans jk).ne)
    rw [area_orient,abs_of_pos pos] at bound
    linarith
  exact convex_boundary_bound (m := b) hb (hs.1 (v 0)) (hs.1 (v 1)) (hs.1 (v 2))
    (hs.1 (v 3)) ⟨ord 0 1 2 (by decide) (by decide),ord 0 1 3 (by decide) (by decide),
      ord 0 2 3 (by decide) (by decide),ord 1 2 3 (by decide) (by decide)⟩

/-- For four hull vertices, some triple occupies at most one quarter of
the containing triangle (absolute area 1/8 in the reference simplex). -/
public theorem convex_four_upper {b : ℝ} {x : Fin 4 → Plane} (hs : IsSpread unitTriangle b x)
    (h4 : Proofs.HeilbronnHull.hullCount x = 4) : b ≤ 1/8 := by
  rcases le_or_gt b 0 with hb | hb
  · linarith
  have nc := Proofs.HeilbronnHull.Heilbronn.noThreeCollinear_of_spread hb (x := x)
    (show Proofs.HeilbronnHull.Heilbronn.IsSpread _ b x from hs)
  have ex := Proofs.HeilbronnHull.exists_hull_chain x (by decide) nc
  rw [h4] at ex
  obtain ⟨f,hf,hchain⟩ := ex
  obtain ⟨g,hg,hseq⟩ := hchain.exists_seq (by decide)
  let v := f ∘ g
  have hv : Function.Injective v := hf.comp hg
  exact convex_subset_upper hs ⟨v,hv⟩ hseq

/-- The smaller triangle among four points occupies at most one third of the
containing triangle. A convex configuration in fact attains at most a quarter. -/
public theorem upper : TriangleRadicalUpperBound 4 [(1, 1)] 3 := by
  intro b x hs
  change b ≤ LeapsInBounds.radical [(1,1)] 3 / 2
  have val : LeapsInBounds.radical [(1,1)] 3 / 2 = 1/6 := by norm_num [LeapsInBounds.radical]
  rw [val]
  rcases le_or_gt b 0 with hb | hb
  · linarith
  have h := Proofs.HeilbronnHull.Heilbronn.triangle_le_hull (n := 4) (by decide) hb (x := x) hs
  by_cases hh : Proofs.HeilbronnHull.hullCount x = 3
  · exact triangular_hull x b hs hh
  have h4 : Proofs.HeilbronnHull.hullCount x = 4 := by omega
  linarith [convex_four_upper hs h4]

end LeapsInBounds.Proofs.HeilbronnTriangleFour
