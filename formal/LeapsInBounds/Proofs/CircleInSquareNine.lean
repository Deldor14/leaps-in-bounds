module

public import LeapsInBounds.Proofs.CircleInSquareBasic
import Mathlib.Tactic

/-! # The nine-circle packing in a square

J. Schaer, *The densest packing of 9 circles in a square* (1965).
We use his three-by-three subdivision. Instead of iterating the shrinking
boxes, take the largest width actually needed by one of the nine points.
If it is positive, the two adjacent gaps in every row and column force
all widths strictly below this maximum. -/

namespace LeapsInBounds.Proofs.CircleInSquareNine

open CircleInSquare CircleInSquareBasic

private abbrev Grid := Fin 3 × Fin 3

private def zone (i : Fin 3) (x : ℝ) : Prop :=
  (i.val : ℝ)*2 ≤ x ∧ x ≤ ((i.val : ℝ)+1)*2

private noncomputable def width (i : Fin 3) (x : ℝ) : ℝ :=
  if i=0 then x else if i=1 then |2*x-6| else 6-x

private theorem width_bounds {i : Fin 3} {x : ℝ} (h : zone i x) :
    0 ≤ width i x ∧ width i x ≤ 2 := by
  fin_cases i <;> norm_num [zone,width,abs_le] at * <;> constructor <;> linarith

private theorem same_zone {i : Fin 3} {x y s : ℝ} (hx : zone i x) (hy : zone i y)
    (wx : width i x ≤ s) (wy : width i y ≤ s) : |x-y| ≤ s := by
  fin_cases i <;> norm_num [zone,width,abs_le] at * <;> constructor <;> linarith

/-- At separation three, a vertical displacement of at most s forces a
horizontal gap strictly larger than 3-s/2 whenever 0<s≤2. -/
private theorem gap {a b v s : ℝ} (ord : a≤b) (pos : 0<s) (small : s≤2)
    (h : |v| ≤ s) (sep : 9 ≤ (a-b)^2 + v^2) : 3-s/2 < b-a := by
  by_contra! hgap
  have v2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have u2 : (b-a)^2 ≤ (3-s/2)^2 :=
    sq_le_sq' (by linarith) hgap
  have hs := mul_nonneg pos.le (sub_nonneg.mpr small)
  nlinarith

private theorem improve (X Y : Grid → ℝ) {s : ℝ} (pos : 0<s) (small : s≤2)
    (hx : ∀ p,zone p.1 (X p)) (hy : ∀ p,zone p.2 (Y p))
    (wx : ∀ p,width p.1 (X p)≤s) (wy : ∀ p,width p.2 (Y p)≤s)
    (sep : ∀ p q,p≠q → 9≤(X p-X q)^2+(Y p-Y q)^2) :
    ∀ p,width p.1 (X p)<s := by
  rintro ⟨i,j⟩
  have x0 := hx (0,j)
  have x1 := hx (1,j)
  have x2 := hx (2,j)
  have w1 := wx (1,j)
  norm_num [zone,width,abs_le] at x0 x1 x2 w1
  have g01 := gap (a:=X (0,j)) (b:=X (1,j)) (by linarith) pos small
    (same_zone (hy (0,j)) (hy (1,j)) (wy (0,j)) (wy (1,j))) (sep _ _ (by simp))
  have g12 := gap (a:=X (1,j)) (b:=X (2,j)) (by linarith) pos small
    (same_zone (hy (1,j)) (hy (2,j)) (wy (1,j)) (wy (2,j))) (sep _ _ (by simp))
  fin_cases i <;> norm_num [width,abs_lt] <;> first | linarith | constructor <;> linarith

private theorem rigid_grid (X Y : Grid → ℝ)
    (hx : ∀ p,zone p.1 (X p)) (hy : ∀ p,zone p.2 (Y p))
    (sep : ∀ p q,p≠q → 9≤(X p-X q)^2+(Y p-Y q)^2) :
    ∀ p,X p=3*(p.1.val:ℝ) ∧ Y p=3*(p.2.val:ℝ) := by
  classical
  let size (p : Grid) := max (width p.1 (X p)) (width p.2 (Y p))
  obtain ⟨r,_,top⟩ := Finset.exists_max_image Finset.univ size Finset.univ_nonempty
  have wx (p : Grid) : width p.1 (X p) ≤ size r := (le_max_left _ _).trans (top p (by simp))
  have wy (p : Grid) : width p.2 (Y p) ≤ size r := (le_max_right _ _).trans (top p (by simp))
  have small : size r ≤ 2 := max_le (width_bounds (hx r)).2 (width_bounds (hy r)).2
  have zero : size r ≤ 0 := by
    by_contra! pos
    have a := improve X Y pos small hx hy wx wy sep r
    have b := improve (fun p => Y p.swap) (fun p => X p.swap) pos small
      (fun p => hy p.swap) (fun p => hx p.swap) (fun p => wy p.swap) (fun p => wx p.swap)
      (fun p q hpq => by
        rw [add_comm]
        exact sep p.swap q.swap (fun h => hpq (by simpa using congrArg Prod.swap h))) r.swap
    have bad : size r < size r := max_lt a (by simpa using b)
    exact (lt_irrefl _ bad)
  have coord {i : Fin 3} {t : ℝ} (h : zone i t) (w : width i t ≤ 0) : t=3*(i.val:ℝ) := by
    fin_cases i <;> norm_num [width,zone,abs_le] at * <;> linarith
  exact fun p => ⟨coord (hx p) ((wx p).trans zero),coord (hy p) ((wy p).trans zero)⟩

/-- Nine points in [0,6]² at mutual distances at least three occupy
exactly its three-by-three grid, up to relabeling. -/
public theorem grid_rigidity (x y : Fin 9 → ℝ)
    (hx : ∀ i,0≤x i ∧ x i≤6) (hy : ∀ i,0≤y i ∧ y i≤6)
    (sep : ∀ i j,i≠j → 9≤(x i-x j)^2+(y i-y j)^2) :
    ∃ e : Fin 9 ≃ (Fin 3 × Fin 3),∀ i,
      x i=3*((e i).1.val:ℝ) ∧ y i=3*((e i).2.val:ℝ) := by
  classical
  let idx (u : ℝ) : Fin 3 := ⟨cell 2 3 u,cell_lt (by decide) u⟩
  let f (i : Fin 9) : Grid := (idx (x i),idx (y i))
  have bounds {t : ℝ} (h : 0≤t ∧ t≤6) : zone (idx t) t :=
    cell_spec (by decide) (by norm_num) h.1 (by norm_num; linarith [h.2])
  have inj : Function.Injective f := by
    intro i j h
    by_contra hij
    have xj := bounds (hx j)
    have yj := bounds (hy j)
    have xe : idx (x i)=idx (x j) := congrArg Prod.fst h
    have ye : idx (y i)=idx (y j) := congrArg Prod.snd h
    rw [← xe] at xj
    rw [← ye] at yj
    have dx := same_zone (bounds (hx i)) xj (width_bounds (bounds (hx i))).2 (width_bounds xj).2
    have dy := same_zone (bounds (hy i)) yj (width_bounds (bounds (hy i))).2 (width_bounds yj).2
    have a := sq_le_sq' (abs_le.mp dx).1 (abs_le.mp dx).2
    have b := sq_le_sq' (abs_le.mp dy).1 (abs_le.mp dy).2
    linarith [sep i j hij]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj,by decide⟩)
  have xe (p : Grid) : idx (x (e.symm p))=p.1 := congrArg Prod.fst (e.apply_symm_apply p)
  have ye (p : Grid) : idx (y (e.symm p))=p.2 := congrArg Prod.snd (e.apply_symm_apply p)
  have grid := rigid_grid (fun p => x (e.symm p)) (fun p => y (e.symm p))
    (fun p => xe p ▸ bounds (hx (e.symm p))) (fun p => ye p ▸ bounds (hy (e.symm p)))
    (fun p q hpq => sep _ _ (fun h => hpq (e.symm.injective h)))
  exact ⟨e,fun i => by simpa using grid (e i)⟩

public theorem lower : RadicalLowerBound 9 [(6,1)] 1 := by
  intro s c packing
  norm_num [radical]
  by_contra! small
  let x (i : Fin 9) := 3/2 * (c i 0 - 1)
  let y (i : Fin 9) := 3/2 * (c i 1 - 1)
  have hb (i : Fin 9) := center_bounds (packing.2.1 i)
  have hx (i : Fin 9) : 0 ≤ x i ∧ x i < 6 := by dsimp [x]; constructor <;> linarith [(hb i).1,(hb i).2.1]
  have hy (i : Fin 9) : 0 ≤ y i ∧ y i < 6 := by dsimp [y]; constructor <;> linarith [(hb i).2.2.1,(hb i).2.2.2]
  obtain ⟨e,grid⟩ := grid_rigidity x y (fun i => ⟨(hx i).1,(hx i).2.le⟩)
    (fun i => ⟨(hy i).1,(hy i).2.le⟩) (fun i j hij => by
      dsimp [x,y]
      nlinarith only [four_le_dist_sq packing hij])
  have right := (grid (e.symm (2,0))).1
  simp at right
  linarith [(hx (e.symm (2,0))).2]

end LeapsInBounds.Proofs.CircleInSquareNine
