module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Book Ramsey cells: a deficiency matrix with row sum 2 is a union of cycles

Let `D` be a symmetric integer matrix with non-negative entries, zero diagonal and all row sums `2`
(`TwoReg D`). Put `T_0 = 2`, `T_1 = D`, `T_{k+2} = D T_{k+1} - T_k` (`tm D k`). Then every vertex `v` has a length
`1 ≤ g ≤ |V|` with `T_g e_v = 2 e_v` (`TwoReg.exists_period`).

Proof without orientations. Start at `x_0 = v` and a neighbour `x_1`. The column of `x_{k+1}` is the sum of two
unit vectors, one of them `e_{x_k}`; let `x_{k+2}` be the other one (`nxt`, `exists_walk`). So
`D e_{x_{k+1}} = e_{x_k} + e_{x_{k+2}}` (`IsWalk`), and by induction `T_k e_{x_i} = e_{x_{i+k}} + e_{x_{i-k}}` for
`k ≤ i` (`IsWalk.tm`). If `(x_j, x_{j+1}) = (x_{j+g}, x_{j+g+1})` for one `j`, the same holds for every `j`
(`IsWalk.shift`). Such `j` exists for the least `g ≥ 1` with `x_{i+g} = x_i` for some `i`, and this `g` is at most
`|V|` (`IsWalk.exists_period`).

Consequence (`TwoReg.aeval_eq_zero`): with the polynomials `T_k` in `ℤ[X]` (`tpoly`), every integer polynomial that
is a multiple of `T_g - 2` for all `1 ≤ g ≤ |V|` annihilates `D`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen.ModTrace
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sequence `T_0 = 2`, `T_1 = D`, `T_{k+2} = D T_{k+1} - T_k`. -/
def tm (D : Matrix V V ℤ) : ℕ → Matrix V V ℤ
  | 0 => (2 : ℤ) • (1 : Matrix V V ℤ)
  | 1 => D
  | (k + 2) => D * tm D (k + 1) - tm D k

/-- A symmetric integer matrix with non-negative entries, zero diagonal and row sums `2`. -/
structure TwoReg (D : Matrix V V ℤ) : Prop where
  symm : ∀ u v, D u v = D v u
  diag : ∀ v, D v v = 0
  nonneg : ∀ u v, 0 ≤ D u v
  row : ∀ v, ∑ u, D v u = 2

/-- Non-negative integers with sum `1` form a unit vector. -/
theorem exists_single_of_sum_one (f : V → ℤ) (h0 : ∀ w, 0 ≤ f w) (hs : ∑ w, f w = 1) :
    ∃ c, ∀ w, f w = if w = c then 1 else 0 := by
  have hex : ∃ c, f c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at hs
  obtain ⟨c, hc⟩ := hex
  have hc1 : 1 ≤ f c := by have := h0 c; omega
  have hsplit := Finset.add_sum_erase univ f (mem_univ c)
  have hrest : 0 ≤ ∑ w ∈ univ.erase c, f w := Finset.sum_nonneg (fun w _ => h0 w)
  have hfc : f c = 1 := by omega
  have hr0 : ∑ w ∈ univ.erase c, f w = 0 := by omega
  refine ⟨c, fun w => ?_⟩
  by_cases hw : w = c
  · simp [hw, hfc]
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => h0 w)).mp hr0 w (by simp [hw])
    simp [hw, this]

variable {D : Matrix V V ℤ}

omit [DecidableEq V] in
theorem TwoReg.col_sum (hD : TwoReg D) (v : V) : ∑ w, D w v = 2 := by
  rw [← hD.row v]
  exact Finset.sum_congr rfl (fun w _ => hD.symm w v)

omit [Fintype V] in
theorem ind_self (a : V) : (if a = a then (1 : ℤ) else 0) = 1 := by simp

omit [Fintype V] in
theorem ind_ne {a b : V} (h : a ≠ b) : (if a = b then (1 : ℤ) else 0) = 0 := by simp [h]

omit [Fintype V] in
theorem ind_nonneg (a b : V) : (0 : ℤ) ≤ if a = b then 1 else 0 := by split_ifs <;> norm_num

/-- The column of `v` is the sum of the unit vector of a neighbour `a` and one more unit vector. -/
theorem TwoReg.col (hD : TwoReg D) {a v : V} (h : 1 ≤ D a v) :
    ∃ c, ∀ w, D w v = (if w = a then 1 else 0) + (if w = c then 1 else 0) := by
  obtain ⟨c, hc⟩ := exists_single_of_sum_one (fun w => D w v - if w = a then 1 else 0)
    (fun w => by
      by_cases hw : w = a
      · rw [hw, ind_self]
        linarith
      · rw [ind_ne hw]
        linarith [hD.nonneg w v])
    (by
      rw [Finset.sum_sub_distrib, hD.col_sum v]
      simp)
  exact ⟨c, fun w => by have h := hc w; beta_reduce at h; linarith⟩

omit [DecidableEq V] in
theorem TwoReg.exists_nbr (hD : TwoReg D) (v : V) : ∃ a, 1 ≤ D a v := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ w, D w v = 0 := fun w => by have := hcon w; have := hD.nonneg w v; omega
  have := hD.col_sum v
  simp [h0] at this

open Classical in
/-- The vertex after `a, v` on the walk. -/
noncomputable def nxt (D : Matrix V V ℤ) (a v : V) : V :=
  if h : ∃ c, ∀ w, D w v = (if w = a then 1 else 0) + (if w = c then 1 else 0) then h.choose else v

theorem nxt_spec {a v : V}
    (hex : ∃ c, ∀ w, D w v = (if w = a then 1 else 0) + (if w = c then 1 else 0)) :
    ∀ w, D w v = (if w = a then 1 else 0) + (if w = nxt D a v then 1 else 0) := by
  unfold nxt
  split
  · rename_i h
    exact h.choose_spec
  · rename_i h
    exact absurd hex h

/-- The walk as a sequence of consecutive pairs. -/
noncomputable def walk (D : Matrix V V ℤ) (v0 a0 : V) : ℕ → V × V
  | 0 => (v0, a0)
  | (k + 1) => ((walk D v0 a0 k).2, nxt D (walk D v0 a0 k).1 (walk D v0 a0 k).2)

/-- A walk: consecutive vertices are adjacent, and the column of `x_{k+1}` is `e_{x_k} + e_{x_{k+2}}`. -/
structure IsWalk (D : Matrix V V ℤ) (x : ℕ → V) : Prop where
  adj : ∀ k, 1 ≤ D (x k) (x (k + 1))
  col : ∀ k w, D w (x (k + 1)) = (if w = x k then 1 else 0) + (if w = x (k + 2) then 1 else 0)

/-- Every vertex starts a walk. -/
theorem TwoReg.exists_walk (hD : TwoReg D) (v : V) : ∃ x : ℕ → V, IsWalk D x ∧ x 0 = v := by
  obtain ⟨a, ha⟩ := hD.exists_nbr v
  have h0 : 1 ≤ D v a := by rw [hD.symm]; exact ha
  let x : ℕ → V := fun k => (walk D v a k).1
  have hx2 : ∀ k, x (k + 2) = nxt D (x k) (x (k + 1)) := fun k => rfl
  have key : ∀ k, 1 ≤ D (x k) (x (k + 1)) ∧
      ∀ w, D w (x (k + 1)) = (if w = x k then 1 else 0) + (if w = x (k + 2) then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨h0, ?_⟩
      rw [hx2]
      exact nxt_spec (hD.col h0)
    | succ k ih =>
      have h1 : 1 ≤ D (x (k + 1)) (x (k + 1 + 1)) := by
        rw [hD.symm, ih.2 (x (k + 2)), ind_self]
        linarith [ind_nonneg (x (k + 2)) (x k)]
      refine ⟨h1, ?_⟩
      rw [hx2]
      exact nxt_spec (hD.col h1)
  exact ⟨x, ⟨fun k => (key k).1, fun k => (key k).2⟩, rfl⟩

namespace IsWalk

variable {x : ℕ → V}

theorem ne (hD : TwoReg D) (hx : IsWalk D x) (k : ℕ) : x (k + 1) ≠ x k := by
  intro h
  have := hx.adj k
  rw [h, hD.diag] at this
  omega

/-- `T_k e_{x_i} = e_{x_{i+k}} + e_{x_{i-k}}` for `k ≤ i`. -/
theorem tm (hx : IsWalk D x) (k : ℕ) :
    (∀ i, k ≤ i → ∀ w, tm D k w (x i) =
      (if w = x (i + k) then 1 else 0) + (if w = x (i - k) then 1 else 0)) ∧
    (∀ i, k + 1 ≤ i → ∀ w, tm D (k + 1) w (x i) =
      (if w = x (i + (k + 1)) then 1 else 0) + (if w = x (i - (k + 1)) then 1 else 0)) := by
  induction k with
  | zero =>
    refine ⟨fun i _ w => ?_, fun i hi w => ?_⟩
    · simp only [ModTrace.tm, Matrix.smul_apply, Matrix.one_apply, add_zero, Nat.sub_zero, smul_eq_mul]
      split_ifs <;> norm_num
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := hx.col j w
      simp only [ModTrace.tm, Nat.add_sub_cancel]
      rw [this]
      ring
  | succ k ih =>
    refine ⟨ih.2, fun i hi w => ?_⟩
    have e1 : ModTrace.tm D (k + 1 + 1) = D * ModTrace.tm D (k + 1) - ModTrace.tm D k := rfl
    rw [e1, Matrix.sub_apply, Matrix.mul_apply]
    have hsum : ∑ u, D w u * ModTrace.tm D (k + 1) u (x i) =
        D w (x (i + (k + 1))) + D w (x (i - (k + 1))) := by
      have : ∀ u, D w u * ModTrace.tm D (k + 1) u (x i) =
          (if u = x (i + (k + 1)) then D w u else 0) + (if u = x (i - (k + 1)) then D w u else 0) := by
        intro u
        rw [ih.2 i (by omega) u]
        split_ifs <;> ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [hsum, ih.1 i (by omega) w]
    have ha := hx.col (i + k) w
    obtain ⟨j, hj⟩ : ∃ j, i - (k + 1) = j + 1 := ⟨i - (k + 1) - 1, by omega⟩
    have hb := hx.col j w
    have e2 : i + (k + 1) = i + k + 1 := by omega
    have e3 : i + (k + 1 + 1) = i + k + 2 := by omega
    have e4 : i - (k + 1 + 1) = j := by omega
    have e5 : i - k = j + 2 := by omega
    rw [e2, ha, hj, hb, e3, e4, e5]
    ring

omit [Fintype V] in
/-- If two consecutive pairs of the walk agree at one index, they agree at every index. -/
theorem shift (hx : IsWalk D x) {g j : ℕ} (h1 : x (j + g) = x j) (h2 : x (j + g + 1) = x (j + 1)) :
    ∀ k, x (k + g) = x k ∧ x (k + g + 1) = x (k + 1) := by
  have fwd : ∀ k, (x (k + g) = x k ∧ x (k + g + 1) = x (k + 1)) →
      (x (k + 1 + g) = x (k + 1) ∧ x (k + 1 + g + 1) = x (k + 1 + 1)) := by
    intro k ⟨ha, hb⟩
    have e1 : k + 1 + g = k + g + 1 := by omega
    refine ⟨by rw [e1, hb], ?_⟩
    have e2 : k + 1 + g + 1 = k + g + 2 := by omega
    rw [e2]
    have hc := hx.col k (x (k + g + 2))
    have hd := hx.col (k + g) (x (k + g + 2))
    rw [hb, hc, ha, ind_self] at hd
    by_contra hne
    rw [ind_ne hne] at hd
    linarith
  have bwd : ∀ k, (x (k + 1 + g) = x (k + 1) ∧ x (k + 1 + g + 1) = x (k + 1 + 1)) →
      (x (k + g) = x k ∧ x (k + g + 1) = x (k + 1)) := by
    intro k ⟨ha, hb⟩
    have e1 : k + 1 + g = k + g + 1 := by omega
    have e2 : k + 1 + g + 1 = k + g + 2 := by omega
    rw [e1] at ha
    rw [e2] at hb
    refine ⟨?_, ha⟩
    have hc := hx.col k (x k)
    have hd := hx.col (k + g) (x k)
    rw [ha, hb, hc, ind_self] at hd
    by_contra hne
    rw [ind_ne (fun h => hne h.symm)] at hd
    linarith
  have h0' : x (0 + g) = x 0 ∧ x (0 + g + 1) = x (0 + 1) := by
    induction j with
    | zero => exact ⟨h1, h2⟩
    | succ j ih => exact ih (bwd j ⟨h1, h2⟩).1 (bwd j ⟨h1, h2⟩).2
  intro k
  induction k with
  | zero => exact h0'
  | succ k ih => exact fwd k ih

/-- A walk returns to its start after `g ≤ |V|` steps, and `T_g e_{x_0} = 2 e_{x_0}`. -/
theorem exists_period (hD : TwoReg D) (hx : IsWalk D x) :
    ∃ g, 1 ≤ g ∧ g ≤ Fintype.card V ∧ ∀ w, ModTrace.tm D g w (x 0) = if w = x 0 then 2 else 0 := by
  -- a repetition among the first `|V| + 1` vertices of the walk
  have hrep : ∃ g, (1 ≤ g ∧ ∃ i, x (i + g) = x i) ∧ g ≤ Fintype.card V := by
    obtain ⟨i, j, hij, hxe⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card V + 1) => x i) (by simp)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · refine ⟨j - i, ⟨by omega, i, ?_⟩, by omega⟩
      have : (i : ℕ) + (j - i) = j := by omega
      rw [this]
      exact hxe.symm
    · refine ⟨i - j, ⟨by omega, j, ?_⟩, by omega⟩
      have : (j : ℕ) + (i - j) = i := by omega
      rw [this]
      exact hxe
  classical
  obtain ⟨g0, hg0, hg0N⟩ := hrep
  have hP : ∃ g, 1 ≤ g ∧ ∃ i, x (i + g) = x i := ⟨g0, hg0⟩
  obtain ⟨g, ⟨hg1, i, hi⟩, hmin', hgle⟩ :
      ∃ g, (1 ≤ g ∧ ∃ i, x (i + g) = x i) ∧ (∀ g' < g, ¬ (1 ≤ g' ∧ ∃ i, x (i + g') = x i)) ∧ g ≤ g0 :=
    ⟨Nat.find hP, Nat.find_spec hP, fun g' h => Nat.find_min hP h, Nat.find_min' hP hg0⟩
  have hgN : g ≤ Fintype.card V := hgle.trans hg0N
  have hmin : ∀ g', 1 ≤ g' → g' < g → ∀ i', x (i' + g') ≠ x i' :=
    fun g' h1 h2 i' h3 => hmin' g' h2 ⟨h1, i', h3⟩
  -- the pairs at `i` and `i + g` agree
  have hdart : x (i + g + 1) = x (i + 1) := by
    have hg2 : g ≠ 1 := by
      rintro rfl
      exact hx.ne hD i hi
    obtain ⟨m, hm⟩ : ∃ m, i + g = m + 1 := ⟨i + g - 1, by omega⟩
    have hm2 : m + 2 = i + g + 1 := by omega
    have hcol := hx.col m (x (i + 1))
    have hadj := hx.adj i
    rw [hD.symm, ← hi, hm] at hadj
    rw [hm2] at hcol
    by_contra hne
    rw [ind_ne (fun h => hne h.symm)] at hcol
    by_cases hb : x (i + 1) = x m
    · by_cases hg3 : g = 2
      · -- a double edge
        subst hg3
        have hc1 := hx.col i (x i)
        rw [hi, ind_self] at hc1
        have hc2 := hx.col (i + 1) (x (i + 1))
        have e2 : i + 1 + 2 = i + 2 + 1 := by omega
        rw [show i + 1 + 1 = i + 2 from rfl, e2, hi, hD.symm, hc1, ind_self, ind_ne (fun h => hne h.symm)] at hc2
        omega
      · have hm' : m = i + 1 + (g - 2) := by omega
        rw [hm'] at hb
        exact hmin (g - 2) (by omega) (by omega) (i + 1) hb.symm
    · rw [ind_ne hb] at hcol
      omega
  have hall := hx.shift hi hdart
  have hxg : x g = x 0 := by
    have := (hall 0).1
    rwa [zero_add] at this
  have hx2g : x (g + g) = x 0 := by
    rw [(hall g).1, hxg]
  refine ⟨g, hg1, hgN, fun w => ?_⟩
  have := (hx.tm g).1 g le_rfl w
  rw [hxg, hx2g, Nat.sub_self] at this
  rw [this]
  split_ifs <;> norm_num

end IsWalk

/-- Every vertex has a length `1 ≤ g ≤ |V|` with `T_g e_v = 2 e_v`. -/
theorem TwoReg.exists_period (hD : TwoReg D) (v : V) :
    ∃ g, 1 ≤ g ∧ g ≤ Fintype.card V ∧ ∀ w, tm D g w v = if w = v then 2 else 0 := by
  obtain ⟨x, hx, rfl⟩ := hD.exists_walk v
  exact hx.exists_period hD

open Polynomial in
/-- The polynomials `T_0 = 2`, `T_1 = X`, `T_{k+2} = X T_{k+1} - T_k`. -/
noncomputable def tpoly : ℕ → Polynomial ℤ
  | 0 => C 2
  | 1 => X
  | (k + 2) => X * tpoly (k + 1) - tpoly k

open Polynomial in
theorem tm_eq_aeval (D : Matrix V V ℤ) (k : ℕ) :
    tm D k = aeval D (tpoly k) ∧ tm D (k + 1) = aeval D (tpoly (k + 1)) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [tpoly, aeval_C, Algebra.algebraMap_eq_smul_one]
      rfl
    · rw [tpoly, aeval_X]
      rfl
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e1 : tm D (k + 1 + 1) = D * tm D (k + 1) - tm D k := rfl
    have e2 : tpoly (k + 1 + 1) = X * tpoly (k + 1) - tpoly k := rfl
    rw [e1, e2, map_sub, map_mul, aeval_X, ih.1, ih.2]

open Polynomial in
/-- An integer polynomial that is a multiple of `T_g - 2` for every `1 ≤ g ≤ |V|` annihilates `D`. -/
theorem TwoReg.aeval_eq_zero (hD : TwoReg D) (F : Polynomial ℤ)
    (hF : ∀ g, 1 ≤ g → g ≤ Fintype.card V → (tpoly g - C 2) ∣ F) : aeval D F = 0 := by
  ext w v
  obtain ⟨g, hg1, hgN, hper⟩ := hD.exists_period v
  obtain ⟨Q, hQ⟩ := hF g hg1 hgN
  have hmat : aeval D (tpoly g - C 2) = tm D g - (2 : ℤ) • (1 : Matrix V V ℤ) := by
    rw [map_sub, aeval_C, Algebra.algebraMap_eq_smul_one]
    exact congrArg (· - (2 : ℤ) • (1 : Matrix V V ℤ)) (tm_eq_aeval D g).1.symm
  have h0 : ∀ u, (tm D g - (2 : ℤ) • (1 : Matrix V V ℤ)) u v = 0 := by
    intro u
    rw [Matrix.sub_apply, hper u, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hprod : aeval D F = aeval D Q * (tm D g - (2 : ℤ) • (1 : Matrix V V ℤ)) := by
    rw [hQ, mul_comm, map_mul]
    exact congrArg (aeval D Q * ·) hmat
  refine (congrFun (congrFun hprod w) v).trans ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero (fun u _ => by rw [h0 u, mul_zero])

end LeapsInBounds.Proofs.BookRamseyGen.ModTrace
