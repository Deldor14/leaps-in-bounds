module

public import LeapsInBounds.Statements.ChromaticNumberSpace
import Mathlib.Tactic

/-! # Coloring by lattice cosets modulo three

This is the Voronoi-slab argument of Arman, Bondarenko, Prymak and
Radchenko (2024). We work in integer coordinates and use the residues
of each coordinate modulo three as colors. -/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.ChromaticTripleLattice

open Finset
open scoped RealInnerProductSpace

abbrev Grid (n : ℕ) := Fin n → ℤ
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def point {n} (z : Grid n) : Space n := WithLp.toLp 2 (fun i => (z i : ℝ))

@[simp] theorem point_apply {n} (z : Grid n) (i : Fin n) : point z i = z i := rfl
@[simp] theorem point_zero {n} : point (0 : Grid n) = 0 := by ext; simp
@[simp] theorem point_add {n} (u v : Grid n) : point (u+v) = point u + point v := by
  ext; simp [Pi.add_apply]
@[simp] theorem point_sub {n} (u v : Grid n) : point (u-v) = point u - point v := by
  ext; simp [Pi.sub_apply]
@[simp] theorem point_neg {n} (u : Grid n) : point (-u) = - point u := by
  ext; simp [Pi.neg_apply]

/-- Every subgroup of the integer grid admits nearest sites. -/
theorem nearest {n} (L : AddSubgroup (Grid n)) (p : Space n) :
    ∃ z ∈ L, ∀ w ∈ L, dist p (point z) ≤ dist p (point w) := by
  classical
  let k : ℤ := ⌈2*‖p‖⌉
  have bound : 2*‖p‖ ≤ (k:ℝ) := Int.le_ceil _
  have kp : 0 ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by linarith [norm_nonneg p])
  let box : Finset (Grid n) :=
    (Fintype.piFinset (fun _ : Fin n => Icc (-k) k)).filter (· ∈ L)
  have zero : (0 : Grid n) ∈ box := by
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => mem_Icc.mpr ⟨by simpa using kp,kp⟩),L.zero_mem⟩
  obtain ⟨z,hz,hmin⟩ := box.exists_min_image (fun w => dist p (point w)) ⟨0,zero⟩
  refine ⟨z,(mem_filter.mp hz).2,fun w hw => ?_⟩
  by_cases near : dist p (point w) ≤ ‖p‖
  · apply hmin
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr ?_),hw⟩
    have total : ‖point w‖ ≤ (k:ℝ) := by
      have tri := dist_triangle (point w) p 0
      rw [dist_zero_right,dist_zero_right,dist_comm (point w) p] at tri
      linarith
    have component := (PiLp.norm_apply_le (point w) i).trans total
    rw [point_apply,Real.norm_eq_abs,abs_le] at component
    exact ⟨by exact_mod_cast component.1,by exact_mod_cast component.2⟩
  · have le := hmin 0 zero
    simpa using le.trans (by simpa using (le_of_not_ge near) : dist p (point 0) ≤ _)

private theorem facet {n} {L : AddSubgroup (Grid n)} {s u : Grid n} (hs : s ∈ L) (hu : u ∈ L)
    {p : Space n} (best : ∀ w ∈ L, dist p (point s) ≤ dist p (point w)) :
    2 * ⟪p-point s, point u⟫ ≤ ‖point u‖^2 := by
  have h := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (best (s+u) (L.add_mem hs hu))
  rw [point_add,dist_eq_norm,dist_eq_norm,← sub_sub,norm_sub_sq_real (p-point s) (point u)] at h
  linarith

/-- The projections of two nearest-site cells onto a lattice direction
give a lower bound on their separation. -/
theorem projection_gap {n} {L : AddSubgroup (Grid n)} {s t u : Grid n}
    (hs : s ∈ L) (ht : t ∈ L) (hu : u ∈ L) {c : ℝ}
    (proj : ⟪point (t-s),point u⟫ = c * ‖point u‖^2) (nonzero : 0 < ‖point u‖)
    {p q : Space n} (hp : ∀ w ∈ L, dist p (point s) ≤ dist p (point w))
    (hq : ∀ w ∈ L, dist q (point t) ≤ dist q (point w)) :
    (c-1)*‖point u‖ ≤ dist q p := by
  have left := facet hs hu hp
  have right := facet ht (L.neg_mem hu) hq
  rw [point_neg,inner_neg_right,norm_neg] at right
  have combine : q-p = (q-point t)+(point t-point s)-(p-point s) := by abel
  have bridge := real_inner_le_norm (q-p) (point u)
  nth_rw 1 [combine] at bridge
  rw [inner_sub_left,inner_add_left,← point_sub,proj] at bridge
  rw [dist_eq_norm]
  apply (mul_le_mul_iff_left₀ nonzero).mp
  linarith only [left,right,bridge]

/-- Sites differing by three times a lattice vector have cells at least
twice the length of that vector apart. -/
theorem separated {n} {L : AddSubgroup (Grid n)} {s t u : Grid n}
    (hs : s ∈ L) (ht : t ∈ L) (hu : u ∈ L) (diff : t-s=u+u+u) (nonzero : 0 < ‖point u‖)
    {p q : Space n} (hp : ∀ w ∈ L, dist p (point s) ≤ dist p (point w))
    (hq : ∀ w ∈ L, dist q (point t) ≤ dist q (point w)) :
    2*‖point u‖ ≤ dist q p := by
  have proj : ⟪point (t-s),point u⟫ = 3 * ‖point u‖^2 := by
    rw [diff,point_add,point_add,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq]
    ring
  linarith only [projection_gap hs ht hu proj nonzero hp hq]

private def residue {n} (z : Grid n) (j : Fin n) : Fin 3 :=
  ⟨(z j % 3).toNat, by omega⟩

/-- An integral lattice containing four times the integer grid can use
coordinate residues to distinguish all cosets modulo three. -/
theorem upper_of_cover {n} (L : AddSubgroup (Grid n))
    (four : ∀ z : Grid n, z+z+z+z ∈ L)
    {a : ℝ} (ha : 0 < a)
    (shortest : ∀ z ∈ L, z ≠ 0 → a < 2 * ‖point z‖)
    (cover : ∀ p : Space n, ∃ z ∈ L, dist p (point z) < a/2) :
    ChromaticNumberSpace.UpperBound n (3^n) := by
  classical
  choose site member best using nearest L
  let palette : (Fin n → Fin 3) ≃ Fin (3^n) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun x => palette (residue (site (a • x))), ?_⟩
  intro x y hxy heq
  let p := a • x
  let q := a • y
  let s := site p
  let t := site q
  have equal : residue s = residue t := palette.injective heq
  have length : dist q p = a := by
    dsimp [p,q]; rw [dist_smul₀,dist_comm y x,hxy,Real.norm_eq_abs,abs_of_pos ha,mul_one]
  let u : Grid n := fun i => (t i-s i)/3
  have diff : t-s=u+u+u := by
    funext j
    have e := congrArg Fin.val (congrFun equal j)
    change (s j % 3).toNat = (t j % 3).toNat at e
    change t j-s j=(t j-s j)/3+(t j-s j)/3+(t j-s j)/3
    omega
  have hu : u ∈ L := by
    have m := L.sub_mem (four u) (L.sub_mem (member q) (member p))
    change u+u+u+u-(t-s) ∈ L at m
    rwa [diff,add_sub_cancel_left] at m
  by_cases same : u = 0
  · have st : t=s := sub_eq_zero.mp (by simpa [same] using diff)
    obtain ⟨v,hv,nearP⟩ := cover p
    obtain ⟨w,hw,nearQ⟩ := cover q
    have P := (best p v hv).trans_lt nearP
    have Q := (best q w hw).trans_lt nearQ
    change dist p (point s) < a/2 at P
    change dist q (point t) < a/2 at Q
    rw [st] at Q
    linarith only [P,Q,length,dist_triangle_right q p (point s)]
  · have hh := shortest u hu same
    have gap := separated (member p) (member q) hu diff (by linarith) (best p) (best q)
    linarith

end LeapsInBounds.Proofs.ChromaticTripleLattice
