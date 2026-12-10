module

public import LeapsInBounds.Statements.ChromaticNumberSpace
import Mathlib.Tactic

/-!
# A seven-coloring of the Euclidean plane

Use the centers `(3a/8, 3b/4)` for integers `a ≡ b mod 2`. Open balls of
radius one half around them cover the plane. Two centers whose residues
`a + 5b mod 7` agree are either identical or at least two units apart.
-/

namespace LeapsInBounds.Proofs.ChromaticNumberPlaneSeven

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma sq_bound {z r : ℝ} (hl : -r ≤ z) (hu : z ≤ r) : z ^ 2 ≤ r ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r + z by linarith)]

/-- In the rectangle about a center, either the center or a center in an
adjacent row is close enough. The estimates are strict even on tile edges. -/
private lemma rectangle (x y : ℝ) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    ∃ a b : ℤ, a % 2 = b % 2 ∧
      (x - (a : ℝ)) ^ 2 + (y - 2 * (b : ℝ)) ^ 2 < (4 / 3 : ℝ) ^ 2 := by
  by_cases h : -(3/4 : ℝ) ≤ x ∧ x ≤ 3/4
  · refine ⟨0, 0, rfl, ?_⟩
    push_cast
    nlinarith [sq_bound h.1 h.2, sq_bound hy.1 hy.2]
  by_cases k : -(3/4 : ℝ) ≤ y ∧ y ≤ 3/4
  · refine ⟨0, 0, rfl, ?_⟩
    push_cast
    nlinarith [sq_bound hx.1 hx.2, sq_bound k.1 k.2]
  obtain ⟨a, ha, hal, hau⟩ : ∃ a : ℤ, a % 2 = 1 ∧
      -(1/4 : ℝ) ≤ x - a ∧ x - a ≤ 1/4 := by
    rcases lt_or_ge x (-(3/4 : ℝ)) with hl | hl
    · exact ⟨-1, rfl, by norm_num; linarith [hx.1], by norm_num; linarith⟩
    · have hu : 3/4 < x := lt_of_not_ge (fun hu => h ⟨hl, hu⟩)
      exact ⟨1, rfl, by norm_num; linarith, by norm_num; linarith [hx.2]⟩
  obtain ⟨b, hb, hbl, hbu⟩ : ∃ b : ℤ, b % 2 = 1 ∧
      -(5/4 : ℝ) ≤ y - 2*b ∧ y - 2*b ≤ 5/4 := by
    rcases lt_or_ge y (-(3/4 : ℝ)) with hl | hl
    · exact ⟨-1, rfl, by norm_num; linarith [hy.1], by norm_num; linarith⟩
    · have hu : 3/4 < y := lt_of_not_ge (fun hu => k ⟨hl, hu⟩)
      exact ⟨1, rfl, by norm_num; linarith, by norm_num; linarith [hy.2]⟩
  exact ⟨a, b, ha.trans hb.symm, by nlinarith [sq_bound hal hau, sq_bound hbl hbu]⟩

private noncomputable def center (a b : ℤ) : Plane := !₂[3/8 * (a : ℝ), 3/4 * (b : ℝ)]

private lemma dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, Real.sq_sqrt (by positivity)]

private lemma covers (p : Plane) :
    ∃ a b : ℤ, a % 2 = b % 2 ∧ dist p (center a b) < 1 / 2 := by
  let x := 8/3 * p 0
  let y := 8/3 * p 1
  let j := ⌊(y+1)/2⌋
  let i := ⌊(x-(j:ℝ)+1)/2⌋
  have hj := Int.floor_le ((y+1)/2)
  have hj' := Int.lt_floor_add_one ((y+1)/2)
  have hi := Int.floor_le ((x-(j:ℝ)+1)/2)
  have hi' := Int.lt_floor_add_one ((x-(j:ℝ)+1)/2)
  change (j : ℝ) ≤ (y+1)/2 at hj
  change (y+1)/2 < (j : ℝ)+1 at hj'
  change (i : ℝ) ≤ (x-(j:ℝ)+1)/2 at hi
  change (x-(j:ℝ)+1)/2 < (i : ℝ)+1 at hi'
  obtain ⟨u, v, huv, hclose⟩ := rectangle (x - (2*i+j)) (y - 2*j)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  refine ⟨2*i+j+u, j+v, by omega, ?_⟩
  apply (sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mp
  rw [dist_sq]
  simp [center]
  dsimp [x, y] at hclose
  nlinarith only [hclose]

/-- A short displacement of equal-colored centers is zero. -/
private lemma short_displacement (a b : ℤ) (hp : a % 2 = b % 2)
    (hc : (a + 5*b) % 7 = 0)
    (h : (a:ℝ)^2 + 4*(b:ℝ)^2 < (16/3:ℝ)^2) : a = 0 ∧ b = 0 := by
  have hs : 9*(a^2 + 4*b^2) < 256 := by
    exact_mod_cast (show (9:ℝ)*((a:ℝ)^2 + 4*(b:ℝ)^2) < 256 by linarith)
  have ha : -5 ≤ a ∧ a ≤ 5 := by
    constructor
    · by_contra! h'; have : a ≤ -6 := by omega
      nlinarith [sq_nonneg (a+6), sq_nonneg b]
    · by_contra! h'; have : 6 ≤ a := by omega
      nlinarith [sq_nonneg (a-6), sq_nonneg b]
  have hb : -2 ≤ b ∧ b ≤ 2 := by
    constructor
    · by_contra! h'; have : b ≤ -3 := by omega
      nlinarith [sq_nonneg (b+3), sq_nonneg a]
    · by_contra! h'; have : 3 ≤ b := by omega
      nlinarith [sq_nonneg (b-3), sq_nonneg a]
  obtain ⟨al, au⟩ := ha
  obtain ⟨bl, bu⟩ := hb
  interval_cases b <;> interval_cases a <;> norm_num at *

private def color (a b : ℤ) : Fin 7 := ⟨((a + 5*b) % 7).toNat, by omega⟩

public theorem upper : ChromaticNumberSpace.UpperBound 2 7 := by
  classical
  choose a b parity close using covers
  refine ⟨fun x => color (a x) (b x), ?_⟩
  intro x y hxy hcolor
  let cx := center (a x) (b x)
  let cy := center (a y) (b y)
  have hx : dist cx x < 1/2 := (dist_comm _ _).trans_lt (close x)
  have hy : dist y cy < 1/2 := close y
  have hcc : dist cx cy < 2 := by
    linarith [dist_triangle cx x cy, dist_triangle x y cy]
  have hs := (sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr hcc
  rw [dist_sq] at hs
  simp [cx, cy, center] at hs
  have he := congrArg Fin.val hcolor
  change ((a x+5*b x)%7).toNat = ((a y+5*b y)%7).toNat at he
  obtain ⟨ha, hb⟩ := short_displacement (a x-a y) (b x-b y)
    (by have := parity x; have := parity y; omega)
    (by omega) (by push_cast; nlinarith only [hs])
  have hc : cx = cy := by
    dsimp [cx, cy]
    rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb]
  rw [hc] at hx
  linarith [dist_triangle x cy y, dist_comm x cy, dist_comm y cy]

end LeapsInBounds.Proofs.ChromaticNumberPlaneSeven
