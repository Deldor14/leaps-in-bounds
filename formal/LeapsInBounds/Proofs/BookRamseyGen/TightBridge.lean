module

public import LeapsInBounds.Proofs.BookRamseyGen.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

/-!
# Book Ramsey cells: the shifted adjacency matrix and tight vertices

For a cell `(m, n, N)` and a reference degree `d0`, put `delta_u = d_u - d0` and
`M = A + diag(delta + c)`. If `CR + 2c = 2h` and `2h = 2 d0 + CB + 2 - N`, then

  `M^2 = E + w 1^T + 1 w^T - D`,  `E = diag(d0 - 2h + c^2 + (2c - 1) delta + delta^2)`,  `w = delta + h`,

where `D` is the matrix of pair deficits `tdef` (`Mz_sq`). The row sums of `D` are the row deficits `rhoAct`
(`rho_row`). Since `M` commutes with `M^2`, the commutator of `M` and `D` is known (`comm_entry`). For a vertex `z`
whose `D` row vanishes and whose degree is `d0` this gives the tight-vertex identity (`tight_C`):

  `2 ∑_{u ~ z} D_uv = rho_v + (4 d0 + 2c + 1 - N - 8h) delta_v - delta_v^2 + 2 ((2c - 1) delta_v + delta_v^2) A_zv`.

For `(5, 10, 31)` with `d0 = 14`, `c = 2`, `h = 4` this is
`2 ∑_{u ~ z} D_uv = rho_v - 2 delta_v - delta_v^2 + 2 (3 delta_v + delta_v^2) A_zv`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (d0 c h : ℤ)

/-- Degree excess over the reference degree `d0`. -/
def dl (u : V) : ℤ := degR G u - d0

/-- The shifted adjacency matrix `M = A + diag(delta + c)`. -/
def Mz : Matrix V V ℤ := fun u v => ar G u v + if u = v then dl G d0 u + c else 0

/-- The diagonal of `E`. -/
def Ez (u : V) : ℤ := d0 - 2 * h + c ^ 2 + (2 * c - 1) * dl G d0 u + dl G d0 u ^ 2

/-- The vector `w = delta + h`. -/
def wz (u : V) : ℤ := dl G d0 u + h

/-- The sum of the degree excesses. -/
def sgm : ℤ := ∑ u, dl G d0 u

/-- The sum of the degree excesses over the red neighbours of `u`. -/
def nbS (u : V) : ℤ := ∑ w, ar G u w * dl G d0 w

/-- A tight vertex: its degree is the reference degree and its row deficit is zero. -/
def Tight (z : V) : Prop := degR G z = d0 ∧ rhoAct G z = 0

omit [Cell] in
theorem Mz_symm (u v : V) : Mz G d0 c u v = Mz G d0 c v u := by
  simp only [Mz, ar_symm G u v]
  by_cases e : u = v
  · subst e; rfl
  · simp [e, Ne.symm e]

omit [Cell] [DecidableEq V] in
theorem sum_ar (u : V) : ∑ w, ar G u w = degR G u := rfl

omit [Cell] in
/-- Entries of `M^2` before the deficits are used. -/
theorem Mz_mul_apply (u v : V) :
    (Mz G d0 c * Mz G d0 c) u v =
      cRR G u v + (dl G d0 u + dl G d0 v + 2 * c) * ar G u v +
        if u = v then (dl G d0 u + c) ^ 2 else 0 := by
  have point (x : V) : Mz G d0 c u x * Mz G d0 c x v =
      ar G u x * ar G v x + (if x = v then ar G u v * (dl G d0 v + c) else 0) +
        (if x = u then (dl G d0 u + c) * ar G u v else 0) +
        (if x = u then (if u = v then (dl G d0 u + c) ^ 2 else 0) else 0) := by
    simp only [Mz, ar_symm G x v]
    by_cases h1 : u = x <;> by_cases h2 : x = v
    · subst h1; subst h2; simp [ar_self]; ring
    · subst h1; simp [h2, ar_self, ar_symm G v u]
    · subst h2; simp [h1, Ne.symm h1, ar_self]
    · have h3 : ¬ x = u := fun e => h1 e.symm
      simp [h1, h2, h3]
  rw [Matrix.mul_apply]
  simp only [point, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, cRR]
  ring

/-- The square of the shifted adjacency matrix. -/
theorem Mz_sq (hc : (CR : ℤ) + 2 * c = 2 * h) (hh : 2 * h = 2 * d0 + CB + 2 - Fintype.card V) (u v : V) :
    (Mz G d0 c * Mz G d0 c) u v =
      (if u = v then Ez G d0 c h u else 0) + wz G d0 h u + wz G d0 h v - tdef G u v := by
  rw [Mz_mul_apply]
  by_cases e : u = v
  · subst e
    have t0 : tdef G u u = 0 := by simp [tdef, ar_self, ab_self]
    simp only [ite_true, cRR_self, ar_self, t0, Ez, wz, dl]
    linarith
  · simp only [e, ite_false]
    by_cases adj : G.Adj u v
    · obtain ⟨a1, -, -, -⟩ := counts_red G e adj
      have h1 : ar G u v = 1 := by simp [ar, adj]
      simp only [h1, a1, wz, dl]
      linarith
    · obtain ⟨a1, a2, -, -⟩ := counts_blue G e adj
      have h1 : ar G u v = 0 := by simp [ar, adj]
      simp only [h1, a2, a1, wz, dl]
      linarith

/-- The row deficit in terms of the degree excesses. -/
theorem rho_row (hc : (CR : ℤ) + 2 * c = 2 * h) (hh : 2 * h = 2 * d0 + CB + 2 - Fintype.card V) (u : V) :
    rhoAct G u = (d0 - 2 * h + 2 * Fintype.card V * h - d0 ^ 2 - 2 * c * d0) +
      ((Fintype.card V : ℤ) - 1 - 2 * d0 - 2 * c) * dl G d0 u - dl G d0 u ^ 2 + sgm G d0 -
      2 * nbS G d0 u := by
  have e1 : ∑ v, ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V) =
      ((Fintype.card V : ℤ) - 1 - degR G u) * (degR G u + CB + 2 - Fintype.card V) +
        (∑ v, degR G v - degR G u - ∑ v, ar G u v * degR G v) := by
    have e : ∀ v, ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V) =
        ab G u v * (degR G u + CB + 2 - Fintype.card V) + ab G u v * degR G v := by intros; ring
    simp only [e, sum_add_distrib, ← sum_mul, sum_ab]
    congr 1
    have p : ∀ v, ab G u v * degR G v =
        degR G v - (if v = u then degR G u else 0) - ar G u v * degR G v := by
      intro v
      by_cases hv : v = u
      · subst hv; simp [ab_self, ar_self]
      · simp only [ab, hv, ite_false]; ring
    simp only [p, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  have e2 : ∑ w, ar G u w * (degR G w - 1) = ∑ w, ar G u w * degR G w - degR G u := by
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_ar]
  have e3 : ∑ w, ar G u w * degR G w = nbS G d0 u + d0 * degR G u := by
    simp only [nbS, dl, mul_sub, sum_sub_distrib, ← sum_mul, sum_ar]
    ring
  have e4 : ∑ v, degR G v = sgm G d0 + Fintype.card V * d0 := by
    simp only [sgm, dl, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [rhoAct_formula, e1, e2, e3, e4]
  have hCR : (CR : ℤ) = 2 * h - 2 * c := by linarith
  have hCB : (CB : ℤ) = 2 * h - 2 * d0 - 2 + Fintype.card V := by linarith
  rw [hCR, hCB]
  simp only [dl]
  ring

omit [Cell] in
/-- Row sums of `M`. -/
theorem Mz_row (u : V) : ∑ x, Mz G d0 c u x = 2 * dl G d0 u + d0 + c := by
  simp only [Mz, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_ar, dl]
  ring

omit [Cell] in
/-- The vector `M w`. -/
theorem Mz_w (u : V) : ∑ x, Mz G d0 c u x * wz G d0 h x =
    nbS G d0 u + h * degR G u + (dl G d0 u + c) * (dl G d0 u + h) := by
  simp only [Mz, wz, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_add,
    ← sum_mul, sum_ar, nbS]
  ring

/-- The entry `(z, v)` of the commutator of `M` and `D`, for a vertex `z` whose `D` row vanishes. -/
theorem comm_entry (hc : (CR : ℤ) + 2 * c = 2 * h) (hh : 2 * h = 2 * d0 + CB + 2 - Fintype.card V)
    (z v : V) (hz : ∀ x, tdef G z x = 0) :
    ∑ u, ar G z u * tdef G u v =
      Mz G d0 c z v * (Ez G d0 c h v - Ez G d0 c h z) +
        (∑ x, Mz G d0 c z x * wz G d0 h x - ∑ x, Mz G d0 c v x * wz G d0 h x) +
        wz G d0 h v * (∑ x, Mz G d0 c z x) - wz G d0 h z * (∑ x, Mz G d0 c v x) := by
  let M : Matrix V V ℤ := Mz G d0 c
  let D : Matrix V V ℤ := fun a b => tdef G a b
  let R : Matrix V V ℤ := fun a b => (if a = b then Ez G d0 c h a else 0) + wz G d0 h a + wz G d0 h b
  have hsq : M * M = R - D := by
    ext a b
    exact Mz_sq G d0 c h hc hh a b
  have hD : D = R - M * M := by rw [hsq]; abel
  have key : M * D - D * M = M * R - R * M := by
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  have k := congrFun (congrFun key z) v
  simp only [Matrix.sub_apply, Matrix.mul_apply] at k
  have l1 : ∑ x, M z x * D x v = ∑ u, ar G z u * tdef G u v := by
    simp only [M, D, Mz, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, hz v,
      mul_zero, add_zero]
  have l2 : ∑ x, D z x * M x v = 0 := by
    simp only [D, hz, zero_mul, sum_const_zero]
  have l3 : ∑ x, M z x * R x v =
      M z v * Ez G d0 c h v + ∑ x, Mz G d0 c z x * wz G d0 h x + wz G d0 h v * ∑ x, Mz G d0 c z x := by
    simp only [M, R, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, ← sum_mul]
    ring
  have l4 : ∑ x, R z x * M x v =
      Ez G d0 c h z * M z v + wz G d0 h z * (∑ x, Mz G d0 c v x) + ∑ x, Mz G d0 c v x * wz G d0 h x := by
    simp only [M, R, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
    rw [show ∑ x, Mz G d0 c x v = ∑ x, Mz G d0 c v x from sum_congr rfl (fun x _ => Mz_symm G d0 c x v),
      show ∑ x, wz G d0 h x * Mz G d0 c x v = ∑ x, Mz G d0 c v x * wz G d0 h x from
        sum_congr rfl (fun x _ => by rw [Mz_symm G d0 c x v]; ring)]
  rw [l1, l2, l3, l4] at k
  simp only [M] at k
  linarith

/-- The tight-vertex identity (C). -/
theorem tight_C (hc : (CR : ℤ) + 2 * c = 2 * h) (hh : 2 * h = 2 * d0 + CB + 2 - Fintype.card V)
    (z v : V) (hz : ∀ x, tdef G z x = 0) (hd : degR G z = d0) :
    2 * ∑ u, ar G z u * tdef G u v =
      rhoAct G v + (4 * d0 + 2 * c + 1 - Fintype.card V - 8 * h) * dl G d0 v - dl G d0 v ^ 2 +
        2 * ((2 * c - 1) * dl G d0 v + dl G d0 v ^ 2) * ar G z v := by
  have hdz : dl G d0 z = 0 := by simp [dl, hd]
  have hrz : rhoAct G z = 0 := by simp [rhoAct, hz]
  have rz := rho_row G d0 c h hc hh z
  have rv := rho_row G d0 c h hc hh v
  rw [hrz, hdz] at rz
  rw [comm_entry G d0 c h hc hh z v hz, Mz_w, Mz_w, Mz_row, Mz_row, hdz, hd]
  by_cases e : z = v
  · subst e
    have a0 : ar G z z = 0 := ar_self G z
    simp only [Mz, ite_true, a0, hdz, hd, Ez, wz]
    linarith
  · simp only [Mz, e, ite_false, add_zero, Ez, wz, hdz]
    have dv : degR G v = dl G d0 v + d0 := by simp [dl]
    rw [dv]
    by_cases adj : G.Adj z v
    · have h1 : ar G z v = 1 := by simp [ar, adj]
      rw [h1]; nlinarith
    · have h1 : ar G z v = 0 := by simp [ar, adj]
      rw [h1]; nlinarith

/-- In a graph of the cell, the `D` row of a tight vertex vanishes. -/
theorem Tight.row (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) {z : V} (hz : Tight G d0 z) (x : V) :
    tdef G z x = 0 := by
  have h0 := (sum_eq_zero_iff_of_nonneg (fun v _ => tdef_nonneg G red blue z v)).mp hz.2
  exact h0 x (mem_univ x)

instance (z : V) : Decidable (Tight G d0 z) := by unfold Tight; infer_instance

omit [Cell] [Fintype V] [DecidableEq V] in
theorem ar_le_one (u w : V) : ar G u w ≤ 1 := by unfold ar; split_ifs <;> norm_num

omit [Cell] [Fintype V] [DecidableEq V] in
theorem ar_zero_or_one (u w : V) : ar G u w = 0 ∨ ar G u w = 1 := by unfold ar; split_ifs <;> simp

omit [Cell] [Fintype V] [DecidableEq V] in
theorem ar_nonneg' (u w : V) : 0 ≤ ar G u w := by unfold ar; split_ifs <;> norm_num

theorem tdef_symm' (u v : V) : tdef G u v = tdef G v u := by
  have h1 : cRR G u v = cRR G v u := by simp only [cRR]; apply sum_congr rfl; intro w _; ring
  have h2 : cBB G u v = cBB G v u := by simp only [cBB]; apply sum_congr rfl; intro w _; ring
  simp only [tdef, h1, h2, ar_symm G u v, ab_symm G u v]

/-- The deficit weight of `v` inside the red neighbourhood of `z` is non-negative. -/
theorem nbD_nonneg (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (z v : V) : 0 ≤ ∑ u, ar G z u * tdef G u v :=
  sum_nonneg (fun u _ => mul_nonneg (ar_nonneg' G z u) (tdef_nonneg G red blue u v))

/-- The deficit weight of `v` inside the red neighbourhood of `z` is at most the row deficit of `v`. -/
theorem nbD_le (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (z v : V) :
    ∑ u, ar G z u * tdef G u v ≤ rhoAct G v := by
  rw [rhoAct]
  apply sum_le_sum
  intro u _
  rw [tdef_symm' G v u]
  have h1 := ar_le_one G z u
  have h2 := tdef_nonneg G red blue u v
  nlinarith

end LeapsInBounds.Proofs.BookRamseyGen
