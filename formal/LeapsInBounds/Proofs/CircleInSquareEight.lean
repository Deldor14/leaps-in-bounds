module

public import LeapsInBounds.Proofs.CircleInSquareEight.Cover
public import LeapsInBounds.Proofs.CircleInSquareEight.Distances
public import LeapsInBounds.Proofs.CircleInSquareEight.Central
public import LeapsInBounds.Proofs.CircleInSquareEight.Obstruction
import Mathlib.Tactic

/-!
# Eight unit disks in a square

J. Schaer and A. Meir, *On a geometric extremum problem*, Canadian Mathematical
Bulletin 8 (1965), DOI 10.4153/CMB-1965-004-x. We use their decomposition of
the square into four corner and four side regions, and the central rotated
square. A vertical subdivision and compatible-group search implement the
geometric exclusions. All vertex coordinates and squared-distance comparisons
are checked in the kernel over ℤ[√3]. The central case uses the four-disk
bound already formalized in this repository.
-/

public section
namespace LeapsInBounds.Proofs.CircleInSquareEight

open CircleInSquare

private theorem separated (p : Fin 8 → Point) (bx : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 < 12)
    (by' : ∀ i, 0 ≤ (p i).2 ∧ (p i).2 < 12) {k : ℝ} (hk : 0 < k)
    (hkr : k*radius.val < 1) (hs : ∀ i j, i ≠ j → 4 ≤ 2*k^2*sqDist (p i) (p j)) : False := by
  classical
  choose r hr using fun i => cover (bx i) (by' i)
  have hrad : 2*radius.val^2 = bound.val := by
    norm_num [radius,bound,Q3.val]
    nlinarith only [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  have radpos : 0 ≤ radius.val := by
    norm_num [radius,Q3.val]
  have threshold : 2*k^2*bound.val < 4 := by
    rw [← hrad]
    nlinarith only [mul_pos (sub_pos.mpr hkr) (show 0<1+k*radius.val by positivity)]
  have adjacent (i j : Fin 8) (hij : i ≠ j) : adj (r i) (r j) = true := by
    cases h : adj (r i) (r j) with
    | true => rfl
    | false =>
      have h' := mul_le_mul_of_nonneg_left (pair_close h (hr i) (hr j)) (show 0≤2*k^2 by positivity)
      linarith only [threshold,h',hs i j hij]
  let g (i : Fin 8) := group (r i)
  have inj : Function.Injective g := by
    intro i j eq
    by_contra hij
    have := same_group _ _ eq
    simp [adjacent i j hij] at this
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  have gr (i : Fin 8) : group (r (e.symm i)) = i := e.apply_symm_apply _
  obtain ⟨sel,hsel,good⟩ := four_indices (fun i => r (e.symm i)) gr
    (fun i j hij => adjacent _ _ (e.symm.injective.ne hij))
  exact central_obstruction (fun i => p (e.symm (sel i))) hk hkr
    (fun i => marked_middle (good i) (hr _))
    (fun i j hij => hs _ _ (e.symm.injective.ne (hsel.ne hij)))

/-- Eight disjoint unit-disk interiors in a containing square force its side
to be at least 2 + √2 + √6. -/
theorem lower : RadicalLowerBound 8 [(2,1),(1,2),(1,6)] 1 := by
  intro s c pack
  norm_num [radical]
  by_contra! h
  let L := Real.sqrt 2 + Real.sqrt 6
  let T := ((s-2)+L)/2
  have limits := fun i => CircleInSquareBasic.center_bounds (pack.2.1 i)
  have hs : 0 ≤ s-2 := by linarith [(limits 0).1,(limits 0).2.1]
  have hL : 0 < L := by dsimp [L];positivity
  have hT : 0 < T := by dsimp [T];positivity
  have left : s-2<T := by dsimp [T,L];linarith
  have right : T<L := by dsimp [T,L];linarith
  let scale := 12/T
  have sc : 0 < scale := by dsimp [scale];positivity
  have scT : scale*T=12 := by dsimp [scale];field_simp
  let z (i : Fin 8) : Point := (scale*(c i 0-1),scale*(c i 1-1))
  have box (u : ℝ) (hu : 1≤u) (hv : u≤s-1) : 0≤scale*(u-1) ∧ scale*(u-1)<12 := by
    refine ⟨mul_nonneg sc.le (by linarith),?_⟩
    rw [← scT]
    exact mul_lt_mul_of_pos_left (by linarith) sc
  let k := T/(12*Real.sqrt 2)
  have hk : 0 < k := by dsimp [k];positivity
  have h2 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have h3 := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  have rpos : 0<radius.val := by
    norm_num [radius,Q3.val]
    nlinarith [Real.sqrt_nonneg 3]
  have rL : L*radius.val=12*Real.sqrt 2 := by
    dsimp [L];rw [h6];norm_num [radius,Q3.val]
    linear_combination 6 * Real.sqrt 2 * h3
  have hkr : k*radius.val < 1 := by
    dsimp [k];rw [div_mul_eq_mul_div,div_lt_one (by positivity)]
    rw [← rL]
    exact mul_lt_mul_of_pos_right right rpos
  have identity : 2*k^2*scale^2 = 1 := by
    dsimp [k,scale]
    field_simp
    nlinarith only [h2]
  apply separated z (fun i => box _ (limits i).1 (limits i).2.1)
    (fun i => box _ (limits i).2.2.1 (limits i).2.2.2) hk hkr
  intro i j hij
  have orig := CircleInSquareBasic.four_le_dist_sq pack hij
  have eq : sqDist (z i) (z j) = scale^2*((c i 0-c j 0)^2+(c i 1-c j 1)^2) := by
    dsimp [sqDist,z];ring
  rw [eq,← mul_assoc,identity,one_mul]
  exact orig

end LeapsInBounds.Proofs.CircleInSquareEight
