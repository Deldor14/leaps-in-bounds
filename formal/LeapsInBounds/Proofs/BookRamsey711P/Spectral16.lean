module

public import LeapsInBounds.Proofs.BookRamsey711P.Cell
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic

/-!
# R(B_7, B_11) <= 37: the profile 16^1 17^36

A trace test in the style of upstream PR 334 (tre1d), with the exact pairing
on `ker (M^2 - 41)`, `M = 2A + 3I`: after removing that kernel (dimension `k`, even, `k >= 20`) and the
three-dimensional equitable space, at most `34 - k` nonzero eigenvalues remain; they `mu` satisfy `33 <= mu^2 <= 49`,
`sum mu = 72` and `sum mu^2 = 1402 - 41 k`. No such family exists.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711P.Spectral16
open Finset LeapsInBounds.Proofs.BookRamseyGen

theorem CR_eq : CR = 6 := rfl
theorem CB_eq : CB = 10 := rfl

/-- Per-value bounds: a real with `33 <= x^2 <= 49` lies in `[-7, -5.74]` or `[5.74, 7]`, and satisfies the chord
inequality on its interval. -/
theorem pos_bounds {x : ℝ} (h1 : 33 ≤ x ^ 2) (h2 : x ^ 2 ≤ 49) (hx : 0 ≤ x) :
    (574 / 100 : ℝ) ≤ x ∧ x ≤ 7 ∧ x ^ 2 ≤ (1274 / 100) * x - 4018 / 100 := by
  have hlo : (574 / 100 : ℝ) ≤ x := by nlinarith
  have hhi : x ≤ 7 := by nlinarith
  exact ⟨hlo, hhi, by nlinarith⟩

theorem neg_bounds {x : ℝ} (h1 : 33 ≤ x ^ 2) (h2 : x ^ 2 ≤ 49) (hx : ¬ 0 ≤ x) :
    -7 ≤ x ∧ x ≤ -(574 / 100 : ℝ) ∧ x ^ 2 ≤ -(1274 / 100) * x - 4018 / 100 := by
  push Not at hx
  have hlo : -7 ≤ x := by nlinarith
  have hhi : x ≤ -(574 / 100 : ℝ) := by nlinarith
  exact ⟨hlo, hhi, by nlinarith⟩

/-- The arithmetic contradiction of the trace test. -/
theorem trace_test {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (k : ℕ) (hk : 20 ≤ k) (hke : Even k)
    (hcard : #s + k ≤ 34) (hb : ∀ i ∈ s, 33 ≤ μ i ^ 2 ∧ μ i ^ 2 ≤ 49)
    (hsum : ∑ i ∈ s, μ i = 72) (hsq : ∑ i ∈ s, μ i ^ 2 = 1402 - 41 * k) : False := by
  classical
  set P := s.filter (fun i => 0 ≤ μ i) with hP
  set N := s.filter (fun i => ¬ 0 ≤ μ i) with hN
  have hcardPN : #P + #N = #s := card_filter_add_card_filter_not _
  have hS : ∑ i ∈ P, μ i + ∑ i ∈ N, μ i = 72 := by
    rw [hP, hN, sum_filter_add_sum_filter_not]; exact hsum
  have hQ : ∑ i ∈ P, μ i ^ 2 + ∑ i ∈ N, μ i ^ 2 = 1402 - 41 * k := by
    rw [hP, hN, sum_filter_add_sum_filter_not]; exact hsq
  have memP : ∀ i ∈ P, i ∈ s ∧ 0 ≤ μ i := fun i hi => mem_filter.mp hi
  have memN : ∀ i ∈ N, i ∈ s ∧ ¬ 0 ≤ μ i := fun i hi => mem_filter.mp hi
  -- sums of the per-value bounds
  have Plo : (574 / 100 : ℝ) * #P ≤ ∑ i ∈ P, μ i := by
    have := sum_le_sum (fun i hi => (pos_bounds (hb i (memP i hi).1).1 (hb i (memP i hi).1).2 (memP i hi).2).1)
    simpa [mul_comm] using this
  have Phi : ∑ i ∈ P, μ i ≤ 7 * #P := by
    have := sum_le_sum (fun i hi => (pos_bounds (hb i (memP i hi).1).1 (hb i (memP i hi).1).2 (memP i hi).2).2.1)
    simpa [mul_comm] using this
  have Pch : ∑ i ∈ P, μ i ^ 2 ≤ (1274 / 100) * ∑ i ∈ P, μ i - (4018 / 100) * #P := by
    have := sum_le_sum (fun i hi => (pos_bounds (hb i (memP i hi).1).1 (hb i (memP i hi).1).2 (memP i hi).2).2.2)
    rw [sum_sub_distrib, ← mul_sum] at this
    simpa [mul_comm] using this
  have Nlo : -7 * (#N : ℝ) ≤ ∑ i ∈ N, μ i := by
    have := sum_le_sum (fun i hi => (neg_bounds (hb i (memN i hi).1).1 (hb i (memN i hi).1).2 (memN i hi).2).1)
    simpa [mul_comm] using this
  have Nhi : ∑ i ∈ N, μ i ≤ -(574 / 100 : ℝ) * #N := by
    have := sum_le_sum (fun i hi => (neg_bounds (hb i (memN i hi).1).1 (hb i (memN i hi).1).2 (memN i hi).2).2.1)
    simpa [mul_comm] using this
  have Nch : ∑ i ∈ N, μ i ^ 2 ≤ -(1274 / 100) * ∑ i ∈ N, μ i - (4018 / 100) * #N := by
    have := sum_le_sum (fun i hi => (neg_bounds (hb i (memN i hi).1).1 (hb i (memN i hi).1).2 (memN i hi).2).2.2)
    rw [sum_sub_distrib, ← mul_sum] at this
    simpa [mul_comm] using this
  have Nsq : 33 * (#N : ℝ) ≤ ∑ i ∈ N, μ i ^ 2 := by
    have := sum_le_sum (fun i hi => (hb i (memN i hi).1).1)
    simpa [mul_comm] using this
  have Pcs : (∑ i ∈ P, μ i) ^ 2 ≤ #P * ∑ i ∈ P, μ i ^ 2 := sq_sum_le_card_mul_sum_sq
  -- case split on the number j of negative values; j >= 3 is impossible by sums alone
  generalize hp : #P = p at *
  generalize hj : #N = j at *
  have hpj : (p : ℝ) + j + k ≤ 34 := by
    have : p + j + k ≤ 34 := by omega
    exact_mod_cast this
  have hk' : (20 : ℝ) ≤ k := by exact_mod_cast hk
  generalize hSp : ∑ i ∈ P, μ i = Sp at *
  generalize hSn : ∑ i ∈ N, μ i = Sn at *
  generalize hQp : ∑ i ∈ P, μ i ^ 2 = Qp at *
  generalize hQn : ∑ i ∈ N, μ i ^ 2 = Qn at *
  have pge (m : ℕ) (h : (m : ℝ) - 1 < p) : m ≤ p := by
    by_contra hc
    have : (p : ℝ) ≤ m - 1 := by
      have : p + 1 ≤ m := by omega
      have : (p : ℝ) + 1 ≤ m := by exact_mod_cast this
      linarith
    linarith
  have hpjN : p + j + k ≤ 34 := by omega
  obtain ⟨r, hr⟩ := hke
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · interval_cases j
    · -- j = 0: all values positive
      simp only [Nat.cast_zero, mul_zero, neg_mul, sub_zero] at Nlo Nhi Nch Nsq hpj
      have h11 : 11 ≤ p := pge 11 (by push_cast; linarith)
      have hk22 : k ≤ 22 := by omega
      have h11' : (11 : ℝ) ≤ p := by exact_mod_cast h11
      have hk22' : (k : ℝ) ≤ 22 := by exact_mod_cast hk22
      linarith
    · -- j = 1
      simp only [Nat.cast_one, mul_one] at Nlo Nhi Nch Nsq hpj
      have h12 : 12 ≤ p := pge 12 (by push_cast; linarith)
      have hk20 : k ≤ 20 := by omega
      have h12' : (12 : ℝ) ≤ p := by exact_mod_cast h12
      have hk20' : (k : ℝ) ≤ 20 := by exact_mod_cast hk20
      linarith
    · -- j = 2: Cauchy-Schwarz on the positive part
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2] at Nlo Nhi Nch Nsq hpj
      have h12 : 12 ≤ p := pge 12 (by push_cast; linarith)
      have hp12 : p = 12 := by omega
      have hk20 : k = 20 := by omega
      subst hp12 hk20
      push_cast at Pcs Pch Phi hQ
      have hSp : (8348 / 100 : ℝ) ≤ Sp := by linarith
      nlinarith [sq_nonneg (Sp - 8348 / 100)]
  · have : (3 : ℝ) ≤ j := by exact_mod_cast hj3
    linarith


/-! ## Structure forced by the profile -/

section Structure
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)

/-- Indicator of `z`. -/
def ez (v : V) : ℤ := if v = z then 1 else 0

theorem sum_ab (u : V) : ∑ v, ab G u v = (Fintype.card V : ℤ) - 1 - degR G u := by
  have h : ∑ v : V, (if v = u then (0 : ℤ) else 1) = Fintype.card V - 1 := by
    have e : ∀ v : V, (if v = u then (0 : ℤ) else 1) = 1 - (if u = v then 1 else 0) := by
      intro v
      by_cases h : v = u
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [e, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_ite_eq, mem_univ,
      ite_true]
  simp only [ab, sum_sub_distrib, h, degR]

omit [DecidableEq V] in
theorem cRR_symm (u v : V) : cRR G u v = cRR G v u := by
  simp only [cRR, mul_comm]

theorem cBB_symm (u v : V) : cBB G u v = cBB G v u := by
  simp only [cBB, mul_comm]

theorem tdef_symm (u v : V) : tdef G u v = tdef G v u := by
  simp only [tdef, ar_symm G u v, ab_symm G u v, cRR_symm G u v, cBB_symm G u v]

omit [Fintype V] [DecidableEq V] in
theorem ar_eq_one {u v : V} (h : G.Adj u v) : ar G u v = 1 := by simp [ar, h]
omit [Fintype V] [DecidableEq V] in
theorem ar_eq_zero {u v : V} (h : ¬ G.Adj u v) : ar G u v = 0 := by simp [ar, h]

variable (hV : Fintype.card V = 37) (hd : ∀ v, degR G v = 17 - ez z v)
include hV hd

/-- Row deficits: `rho_z = 0`, `rho_u = 2 [u ~ z]` otherwise. -/
theorem rho_val (u : V) : rhoAct G u = 2 * ar G u z * (1 - ez z u) := by
  have hs1 : ∑ v, ab G u v * ez z v = ab G u z := by simp [ez, mul_ite, sum_ite_eq']
  have hs2 : ∑ w, ar G u w * ez z w = ar G u z := by simp [ez, mul_ite, sum_ite_eq']
  have e1 : ∑ v, ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V) =
      (degR G u - 8) * ∑ v, ab G u v - ∑ v, ab G u v * ez z v := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    rw [hd v, hV]
    simp only [CB_eq]
    push_cast
    ring
  have e2 : ∑ w, ar G u w * (degR G w - 1) = 16 * degR G u - ∑ w, ar G u w * ez z w := by
    rw [show (16 : ℤ) * degR G u = ∑ w, 16 * ar G u w by rw [degR, mul_sum], ← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    rw [hd w]
    ring
  rw [rhoAct_formula, e1, e2, hs1, hs2, sum_ab, hV, hd u]
  by_cases hu : u = z
  · subst hu
    simp [ez, ab_self, ar_self, CR_eq]
  · rw [ab_of_ne G hu]
    simp [ez, hu, CR_eq]
    ring



variable (red : ¬ LeapsInBounds.BookRamsey.HasBook G 7) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11)
include red blue

/-- Every pair at `z` or at a blue neighbour of `z` has deficit zero. -/
theorem tdef_zero (u v : V) (hu : u = z ∨ ¬ G.Adj u z) : tdef G u v = 0 := by
  have h0 : rhoAct G u = 0 := by
    rw [rho_val G z hV hd]
    rcases hu with hu | hu
    · subst hu; simp [ez]
    · simp [ar_eq_zero G hu]
  rw [rhoAct] at h0
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => tdef_nonneg G red blue u w)).mp h0 v (mem_univ v)

/-- Red neighbours of `u` among the red neighbours of `z`. -/
theorem block_c (u : V) :
    cRR G u z = 16 * ez z u + 6 * ar G z u + 8 * ab G z u := by
  by_cases hu : u = z
  · subst hu; rw [cRR_self, hd]; simp [ez, ar_self, ab_self]
  have ne : z ≠ u := Ne.symm hu
  rw [cRR_symm]
  by_cases adj : G.Adj z u
  · have c := (counts_red G ne adj).1
    rw [tdef_zero G z hV hd red blue z u (Or.inl rfl)] at c
    rw [c, ar_eq_one G adj, ab_of_ne G ne, ar_eq_one G adj]; simp [ez, hu, CR_eq]
  · have c := counts_blue G ne adj
    rw [tdef_zero G z hV hd red blue z u (Or.inl rfl)] at c
    rw [c.2.1, c.1, hd z, hd u, hV, ar_eq_zero G adj, ab_of_ne G ne, ar_eq_zero G adj]
    simp [ez, hu, CB_eq]

/-- Red neighbours of `u` among the blue neighbours of `z`. -/
theorem block_b (u : V) :
    cBR G z u = 10 * ar G z u + 9 * ab G z u := by
  by_cases hu : u = z
  · subst hu
    have r := red_split G u u
    rw [cRR_self, ar_self, sub_zero] at r
    have : cBR G u u = cRB G u u := by simp only [cBR, cRB, mul_comm]
    rw [this, ar_self, ab_self]; linarith
  have ne : z ≠ u := Ne.symm hu
  by_cases adj : G.Adj z u
  · have c := counts_red G ne adj
    rw [tdef_zero G z hV hd red blue z u (Or.inl rfl)] at c
    rw [c.2.2.2, c.1, hd u, ar_eq_one G adj, ab_of_ne G ne, ar_eq_one G adj]; simp [ez, hu, CR_eq]
  · have c := counts_blue G ne adj
    have cr : cRR G z u = 8 := by
      have := block_c G z hV hd red blue u
      rw [cRR_symm, ar_eq_zero G adj, ab_of_ne G ne, ar_eq_zero G adj] at this
      simpa [ez, hu] using this
    rw [c.2.2.2, cr, hd u, ar_eq_zero G adj, ab_of_ne G ne, ar_eq_zero G adj]; simp [ez, hu]

omit hV hd red blue in
theorem tdef_self (u : V) : tdef G u u = 0 := by simp [tdef, ar_self, ab_self]

omit red blue in
/-- Entrywise form of `A^2 + 3A - 8I = 9J - e b^T - b e^T - e e^T - T`. -/
theorem sq_entry (u v : V) :
    cRR G u v + 3 * ar G u v - 8 * (if u = v then 1 else 0) =
      9 - ez z u * ab G z v - ab G z u * ez z v - ez z u * ez z v - tdef G u v := by
  by_cases huv : u = v
  · subst huv
    rw [cRR_self, hd, tdef_self, ar_self]
    by_cases hu : u = z
    · subst hu; simp [ez, ab_self]
    · simp [ez, hu]
  have ne := huv
  by_cases adj : G.Adj u v
  · have c := (counts_red G ne adj).1
    rw [c, ar_eq_one G adj]
    by_cases hu : u = z
    · subst hu
      have hv : v ≠ u := Ne.symm ne
      rw [ab_of_ne G ne, ar_eq_one G adj]
      simp [ez, hv, huv, CR_eq]; ring
    by_cases hv : v = z
    · subst hv
      rw [ab_of_ne G (Ne.symm ne), ar_symm, ar_eq_one G adj]
      simp [ez, hu, CR_eq]; ring
    simp [ez, hu, hv, huv, CR_eq]; ring
  · have c := counts_blue G ne adj
    rw [c.2.1, c.1, hd u, hd v, hV, ar_eq_zero G adj]
    by_cases hu : u = z
    · subst hu
      have hv : v ≠ u := Ne.symm ne
      rw [ab_of_ne G ne, ar_eq_zero G adj]
      simp [ez, hv, huv, CB_eq]; ring
    by_cases hv : v = z
    · subst hv
      have adj' : ¬ G.Adj v u := fun h => adj h.symm
      rw [ab_of_ne G (Ne.symm ne), ar_eq_zero G adj']
      simp [ez, hu, CB_eq]; ring
    simp [ez, hu, hv, huv, CB_eq]; ring

omit red blue in
/-- Row sums of the deficit matrix are at most 2. -/
theorem tdef_row (u : V) : ∑ v, tdef G u v ≤ 2 := by
  have := rho_val G z hV hd u
  rw [rhoAct] at this
  rw [this]
  unfold ar ez
  split_ifs <;> norm_num

/-- The deficit matrix lives on the red neighbourhood of `z`. -/
theorem tdef_supp (u v : V) (h : tdef G u v ≠ 0) : G.Adj u z ∧ u ≠ z := by
  by_contra hc
  apply h
  apply tdef_zero G z hV hd red blue u v
  by_cases hu : u = z
  · exact Or.inl hu
  · exact Or.inr (fun ha => hc ⟨ha, hu⟩)

end Structure

/-! ## Matrices and vectors over a commutative ring -/

section Linear
open Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
  (R : Type*) [CommRing R]

def Am : Matrix V V R := fun u w => (ar G u w : R)
def Tm : Matrix V V R := fun u w => (tdef G u w : R)
def evec : V → R := fun v => (ez z v : R)
def bvec : V → R := fun v => (ab G z v : R)
def cvec : V → R := fun v => (ar G z v : R)

omit [DecidableEq V] in
theorem Am_sq_apply (u w : V) : (Am G R * Am G R) u w = (cRR G u w : R) := by
  simp only [Am, Matrix.mul_apply, cRR]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [ar_symm G x w]

def Mm : Matrix V V R := (2 : R) • Am G R + (3 : R) • (1 : Matrix V V R)

omit [Fintype V] [DecidableEq V] in
theorem Am_symm : (Am G R).IsSymm := by
  ext u w; simp [Am, ar_symm G u w]

omit [Fintype V] in
theorem Mm_symm : (Mm G R).IsSymm := by
  simp only [Mm, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    (Am_symm G R).eq]

theorem Tm_symm : (Tm G R).IsSymm := by
  ext u w; simp [Tm, tdef_symm G u w]

theorem Mm_sq : Mm G R * Mm G R =
    (4 : R) • (Am G R * Am G R + (3 : R) • Am G R - (8 : R) • (1 : Matrix V V R)) +
      (41 : R) • (1 : Matrix V V R) := by
  simp only [Mm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  module

theorem Am_e (u : V) : (Am G R *ᵥ evec z R) u = cvec G z R u := by
  simp [Am, evec, cvec, mulVec, dotProduct, ez, ar_symm G u z]

variable (hV : Fintype.card V = 37) (hd : ∀ v, degR G v = 17 - ez z v)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G 7) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11)
include hV hd red blue

theorem Am_b (u : V) : (Am G R *ᵥ bvec G z R) u = 10 * cvec G z R u + 9 * bvec G z R u := by
  have h := block_b G z hV hd red blue u
  have e : (Am G R *ᵥ bvec G z R) u = (cBR G z u : R) := by
    simp only [Am, bvec, mulVec, dotProduct, cBR]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [e, h, ar_symm G z u]
  simp [cvec, bvec, ar_symm G z u]

theorem Am_c (u : V) :
    (Am G R *ᵥ cvec G z R) u = 16 * evec z R u + 6 * cvec G z R u + 8 * bvec G z R u := by
  have h := block_c G z hV hd red blue u
  have e : (Am G R *ᵥ cvec G z R) u = (cRR G u z : R) := by
    simp only [Am, cvec, mulVec, dotProduct, cRR]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [e, h]
  simp [evec, cvec, bvec]

omit red blue in
/-- Matrix form of `A^2 + 3A - 8I = 9J - e b^T - b e^T - e e^T - T`. -/
theorem sq_matrix :
    Am G R * Am G R + (3 : R) • Am G R - (8 : R) • (1 : Matrix V V R) =
      (9 : R) • Matrix.of (fun _ _ => (1 : R)) - vecMulVec (evec z R) (bvec G z R) -
        vecMulVec (bvec G z R) (evec z R) - vecMulVec (evec z R) (evec z R) - Tm G R := by
  ext u w
  have h := congrArg (Int.cast : ℤ → R) (sq_entry G z hV hd u w)
  push_cast at h
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.of_apply, vecMulVec_apply, Am_sq_apply, Tm, evec, bvec]
  simp only [Am]
  linear_combination h

omit hV hd red blue in
theorem dot_ee : evec z R ⬝ᵥ evec z R = 1 := by simp [evec, ez, dotProduct]

omit hV hd red blue in
theorem dot_e (x : V → R) : evec z R ⬝ᵥ x = x z := by simp [evec, ez, dotProduct]

omit hV hd red blue in
theorem dot_eb : evec z R ⬝ᵥ bvec G z R = 0 := by simp [dot_e, bvec, ab_self]

omit hV hd red blue in
theorem dot_ec : evec z R ⬝ᵥ cvec G z R = 0 := by simp [dot_e, cvec, ar_self]

omit hV red blue in
theorem dot_cc : cvec G z R ⬝ᵥ cvec G z R = 16 := by
  have h : degR G z = 16 := by rw [hd]; simp [ez]
  have h2 : ((∑ w, ar G z w : ℤ) : R) = ((16 : ℤ) : R) := by rw [show (∑ w, ar G z w : ℤ) = 16 from h]
  push_cast at h2
  simp only [cvec, dotProduct]
  have e : ∀ w, (ar G z w : R) * ar G z w = ar G z w := by
    intro w; unfold ar; split_ifs <;> simp
  simp only [e]
  exact h2

omit red blue in
theorem dot_bb : bvec G z R ⬝ᵥ bvec G z R = 20 := by
  have h := sum_ab G z
  rw [hV, hd] at h
  have h1 : (∑ w, ab G z w : ℤ) = 20 := by simp [ez] at h; linarith
  have h2 : ((∑ w, ab G z w : ℤ) : R) = ((20 : ℤ) : R) := by rw [h1]
  push_cast at h2
  simp only [bvec, dotProduct]
  have e : ∀ w, (ab G z w : R) * ab G z w = ab G z w := by
    intro w
    by_cases hw : w = z
    · subst hw; simp [ab_self]
    · rw [ab_of_ne G (Ne.symm hw)]; unfold ar; split_ifs <;> simp
  simp only [e]
  exact h2

theorem dot_bc : bvec G z R ⬝ᵥ cvec G z R = 0 := by
  have h := block_b G z hV hd red blue z
  simp only [ar_self, ab_self, mul_zero, add_zero] at h
  have h2 : ((cBR G z z : ℤ) : R) = ((0 : ℤ) : R) := by rw [h]
  simp only [cBR] at h2
  push_cast at h2
  simp only [bvec, cvec, dotProduct]
  exact h2

omit red blue in
/-- On vectors orthogonal to `e`, `b` and the all-ones vector, `M^2 = 41 - 4T`. -/
theorem Mm_sq_mulVec (x : V → R) (h1 : ∑ v, x v = 0) (he : evec z R ⬝ᵥ x = 0)
    (hb : bvec G z R ⬝ᵥ x = 0) :
    (Mm G R * Mm G R) *ᵥ x = (41 : R) • x - (4 : R) • (Tm G R *ᵥ x) := by
  rw [Mm_sq, sq_matrix G z R hV hd]
  have hJ : (Matrix.of (fun _ _ => (1 : R)) : Matrix V V R) *ᵥ x = 0 := by
    funext u; simp [mulVec, dotProduct, h1]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJ,
    vecMulVec_mulVec, he, hb, MulOpposite.op_zero, zero_smul, smul_zero, sub_zero]
  module

omit hV hd red blue in
theorem Mm_e : Mm G R *ᵥ evec z R = (2 : R) • cvec G z R + (3 : R) • evec z R := by
  funext u
  simp only [Mm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Am_e]

theorem Mm_b : Mm G R *ᵥ bvec G z R = (21 : R) • bvec G z R + (20 : R) • cvec G z R := by
  funext u
  simp only [Mm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Am_b G z R hV hd red blue]
  ring

theorem Mm_c :
    Mm G R *ᵥ cvec G z R = (32 : R) • evec z R + (16 : R) • bvec G z R + (15 : R) • cvec G z R := by
  funext u
  simp only [Mm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Am_c G z R hV hd red blue]
  ring

/-- `T` kills vectors supported on `Z0`. -/
theorem Tm_mulVec_Z0 (x : V → R) (hx : ∀ w, ab G z w = 0 → x w = 0) : Tm G R *ᵥ x = 0 := by
  funext u
  simp only [mulVec, dotProduct, Tm, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hb : ab G z w = 0
  · simp [hx w hb]
  have hwz : w ≠ z := by intro h; subst h; exact hb (ab_self G w)
  have hadj : ¬ G.Adj w z := by
    intro h
    apply hb
    rw [ab_of_ne G (Ne.symm hwz), ar_eq_one G h.symm]; ring
  rw [tdef_symm G u w, tdef_zero G z hV hd red blue w u (Or.inr hadj)]
  simp

omit [DecidableEq V] hV hd red blue in
theorem quad_aux (T : V → V → ℝ) (y : V → ℝ) (hsym : ∀ u w, T u w = T w u) :
    ∑ u, ∑ w, T u w * ((y u ^ 2 + y w ^ 2) / 2) = ∑ u, y u ^ 2 * ∑ w, T u w := by
  have hs : ∑ u, ∑ w, T u w * y w ^ 2 = ∑ u, ∑ w, T u w * y u ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro w _
    rw [hsym]
  have e : ∀ u w, T u w * ((y u ^ 2 + y w ^ 2) / 2) = (T u w * y u ^ 2) / 2 + (T u w * y w ^ 2) / 2 := by
    intro u w; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_div, hs, Finset.mul_sum]
  rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ (two_ne_zero)]
  apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro w _; ring

/-- `|x^T T x| <= 2 |x|^2`: `T >= 0`, symmetric, row sums at most 2. -/
theorem Tm_quad (x : V → ℝ) :
    -(2 * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (Tm G ℝ *ᵥ x) ∧ x ⬝ᵥ (Tm G ℝ *ᵥ x) ≤ 2 * (x ⬝ᵥ x) := by
  have hT0 (u w : V) : 0 ≤ (tdef G u w : ℝ) := by exact_mod_cast tdef_nonneg G red blue u w
  have hrow (u : V) : ∑ w, (tdef G u w : ℝ) ≤ 2 := by
    have := tdef_row G z hV hd u
    exact_mod_cast this
  have hexp : x ⬝ᵥ (Tm G ℝ *ᵥ x) = ∑ u, ∑ w, (tdef G u w : ℝ) * (x u * x w) := by
    simp only [dotProduct, mulVec, Tm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro w _; ring
  have hq := quad_aux (fun u w => (tdef G u w : ℝ)) x (fun u w => by simp [tdef_symm G u w])
  have hb : ∑ u, x u ^ 2 * ∑ w, (tdef G u w : ℝ) ≤ 2 * (x ⬝ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    rw [← Finset.mul_sum]
    nlinarith [hrow u, sq_nonneg (x u)]
  have hup : ∑ u, ∑ w, (tdef G u w : ℝ) * (x u * x w) ≤
      ∑ u, ∑ w, (tdef G u w : ℝ) * ((x u ^ 2 + x w ^ 2) / 2) := by
    apply Finset.sum_le_sum; intro u _; apply Finset.sum_le_sum; intro w _
    apply mul_le_mul_of_nonneg_left _ (hT0 u w)
    nlinarith [sq_nonneg (x u - x w)]
  have hlo : -(∑ u, ∑ w, (tdef G u w : ℝ) * ((x u ^ 2 + x w ^ 2) / 2)) ≤
      ∑ u, ∑ w, (tdef G u w : ℝ) * (x u * x w) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro u _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro w _
    have := mul_le_mul_of_nonneg_left (show -((x u ^ 2 + x w ^ 2) / 2) ≤ x u * x w by
      nlinarith [sq_nonneg (x u + x w)]) (hT0 u w)
    linarith
  rw [hexp]
  constructor <;> linarith

end Linear

/-! ## Rational part: the 41-eigenspace of `M^2` orthogonal to `e`, `b`, `c`

`quadratic_trace_zero_and_even`, `cleanExtend`, `cleanCoordinateSum` and `cleanSupportSpace_finrank` are copied
from upstream PR 334 (tre1d), files `BookRamsey611/RationalQuadraticTrace.lean` and
`BookRamsey611/CleanSpectralObstruction.lean` at fork commit 2edd8a47 (not imported: that code is not on this
branch). -/

section QuadraticTrace
open Polynomial
variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- An endomorphism whose square is a nonsquare scalar has trace zero and even dimension. -/
theorem quadratic_trace_zero_and_even (T : Module.End F M) {a : F}
    (ha : ¬ IsSquare a) (hT : ∀ x, T (T x) = a • x) :
    LinearMap.trace F M T = 0 ∧ Even (Module.finrank F M) := by
  classical
  let p : F[X] := X ^ 2 - C a
  have hp : Irreducible p := irreducible_X_pow_sub_C_of_prime Nat.prime_two fun x hx =>
    ha ⟨x, by simpa [pow_two] using hx.symm⟩
  have hmonic : p.Monic := monic_X_pow_sub_C a (by decide)
  have hdegree : p.natDegree = 2 := natDegree_X_pow_sub_C a
  let K := AdjoinRoot p
  let : Fact (Irreducible p) := ⟨hp⟩
  let : Field K := inferInstanceAs (Field (AdjoinRoot p))
  let : Algebra F K := inferInstanceAs (Algebra F (AdjoinRoot p))
  let r : K := AdjoinRoot.root p
  have hr : r ^ 2 = algebraMap F K a := by
    have h := AdjoinRoot.eval₂_root p
    simpa [p, r, sub_eq_zero, ← AdjoinRoot.algebraMap_eq] using h
  have heval : aeval T p = 0 := by
    have hmul : T ^ 2 = algebraMap F (Module.End F M) a := by
      ext x
      exact hT x
    simp [p, hmul]
  have hfactor (q : F[X]) (hq : q ∈ Ideal.span {p}) : aeval T q = 0 := by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hq
    rw [map_mul, heval, zero_mul]
  let action : K →+* Module.End F M :=
    Ideal.Quotient.lift (Ideal.span {p}) (aeval T).toRingHom hfactor
  have hmk (q : F[X]) : action (AdjoinRoot.mk p q) = aeval T q := rfl
  let : Module K M := Module.compHom M action
  have hbase (s : F) (x : M) : algebraMap F K s • x = s • x := by
    change (action (algebraMap F K s)) x = s • x
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, hmk, aeval_C]
    rfl
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_smul hbase
  let : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite F K M
  have haction (x : M) : T x = r • x := by
    change T x = action (AdjoinRoot.root p) x
    rw [← AdjoinRoot.mk_X, hmk, aeval_X]
  let b : Module.Basis (Fin 2) F K := (AdjoinRoot.powerBasis' hmonic).basis.reindex
    (finCongr hdegree)
  have hb (i : Fin 2) : b i = r ^ (i : ℕ) := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  have hb0 : b 0 = 1 := by simpa using hb 0
  have hb1 : b 1 = r := by simpa using hb 1
  let c := Module.finBasis K M
  let basis := b.smulTower c
  constructor
  · rw [LinearMap.trace_eq_matrix_trace F basis, Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    rcases i with ⟨i, j⟩
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, basis, Module.Basis.smulTower_repr_mk,
      Module.Basis.smulTower_apply, haction, ← mul_smul, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    fin_cases i
    · change b.repr (r * b 0) 0 = 0
      rw [hb0, mul_one, ← hb1, Module.Basis.repr_self]
      simp
    · change b.repr (r * b 1) 1 = 0
      rw [hb1, ← pow_two, hr]
      rw [← mul_one (algebraMap F K a), ← Algebra.smul_def, ← hb0, map_smul,
        Finsupp.smul_apply, Module.Basis.repr_self]
      simp
  · rw [Module.finrank_eq_card_basis basis, Fintype.card_prod, Fintype.card_fin]
    exact even_two_mul _

end QuadraticTrace

section CleanSupport
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extend a vector on the chosen vertices by zero. -/
def cleanExtend (C : Finset V) : (C → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun x i := if hi : i ∈ C then x ⟨i, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ C <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i ∈ C <;> simp [hi]

omit [Fintype V] in
theorem cleanExtend_injective (C : Finset V) : Function.Injective (cleanExtend C) := by
  intro x y heq
  funext i
  simpa [cleanExtend, i.property] using congrFun heq i.val

/-- The coordinate sum on the chosen vertices. -/
def cleanCoordinateSum (C : Finset V) : (C → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, x i
  map_add' x y := Finset.sum_add_distrib
  map_smul' a x := by
    change (∑ i, a * x i) = a * ∑ i, x i
    exact (Finset.mul_sum _ _ _).symm

theorem sum_cleanExtend (C : Finset V) (x : C → ℚ) :
    (∑ i, cleanExtend C x i) = cleanCoordinateSum C x := by
  unfold cleanCoordinateSum
  change (∑ i, if hi : i ∈ C then x ⟨i, hi⟩ else 0) = ∑ i, x i
  rw [← Finset.sum_subset (Finset.subset_univ C) (fun i _ hi => dite_eq_right hi),
    ← Finset.sum_attach C (fun i => if hi : i ∈ C then x ⟨i, hi⟩ else 0)]
  simp

/-- The zero-sum subspace on the chosen vertices, embedded in the ambient space. -/
def cleanSupportSpace (C : Finset V) : Submodule ℚ (V → ℚ) :=
  (LinearMap.ker (cleanCoordinateSum C)).map (cleanExtend C)

theorem cleanSupportSpace_finrank (C : Finset V) (hn : C.Nonempty) :
    Module.finrank ℚ (cleanSupportSpace C) = C.card - 1 := by
  have hsum : cleanCoordinateSum C ≠ 0 := by
    obtain ⟨i, hi⟩ := hn
    intro heq
    have := LinearMap.congr_fun heq (Pi.single (⟨i, hi⟩ : C) 1)
    simp [cleanCoordinateSum] at this
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hsum
  simp at hd
  rw [cleanSupportSpace, ← ((LinearMap.ker (cleanCoordinateSum C)).equivMapOfInjective
    (cleanExtend C) (cleanExtend_injective C)).finrank_eq]
  omega

end CleanSupport

/-! ## Real spectral step: counting the nonzero eigenvalues of `N = M P'` -/

section RealStep
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace as a sum of quadratic forms over the columns of the eigenvector matrix of `N`. -/
theorem trace_eq_sum_quad {N : Matrix n n ℝ} (hN : N.IsHermitian) (B : Matrix n n ℝ) :
    B.trace = ∑ j, (fun i => hN.eigenvectorUnitary.1 i j) ⬝ᵥ
      (B *ᵥ fun i => hN.eigenvectorUnitary.1 i j) := by
  set U : Matrix n n ℝ := hN.eigenvectorUnitary.1 with hUdef
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hN.eigenvectorUnitary.2
  have e1 : B.trace = (star U * B * U).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, hU, mul_one]
  rw [e1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.star_apply,
    star_trivial, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- If `P` is a symmetric idempotent with `P N = N`, and `33 |v|^2 <= |N v|^2 <= 49 |v|^2` on the range of `P`,
then the nonzero eigenvalues of `N` number at most `tr P`, satisfy `33 <= mu^2 <= 49`, and carry the traces. -/
theorem spectral_count {N P : Matrix n n ℝ} (hN : N.IsHermitian) (hPs : P.IsSymm) (hPP : P * P = P)
    (hPN : P * N = N)
    (hq : ∀ v : n → ℝ, P *ᵥ v = v →
      33 * (v ⬝ᵥ v) ≤ (N *ᵥ v) ⬝ᵥ (N *ᵥ v) ∧ (N *ᵥ v) ⬝ᵥ (N *ᵥ v) ≤ 49 * (v ⬝ᵥ v)) :
    ∃ s : Finset n, ((#s : ℕ) : ℝ) ≤ P.trace ∧
      (∀ i ∈ s, 33 ≤ hN.eigenvalues i ^ 2 ∧ hN.eigenvalues i ^ 2 ≤ 49) ∧
      ∑ i ∈ s, hN.eigenvalues i = N.trace ∧ ∑ i ∈ s, hN.eigenvalues i ^ 2 = (N * N).trace := by
  let v : n → n → ℝ := fun j i => hN.eigenvectorUnitary.1 i j
  have hv (j : n) : N *ᵥ v j = hN.eigenvalues j • v j := by
    have := hN.mulVec_eigenvectorBasis j
    simpa [v, Matrix.IsHermitian.eigenvectorUnitary_apply] using this
  have hnorm (j : n) : v j ⬝ᵥ v j = 1 := by
    have hU : star hN.eigenvectorUnitary.1 * hN.eigenvectorUnitary.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hN.eigenvectorUnitary.2
    have := congrFun (congrFun hU j) j
    simpa [Matrix.mul_apply, Matrix.star_apply, dotProduct, v] using this
  have hfix (j : n) (hj : hN.eigenvalues j ≠ 0) : P *ᵥ v j = v j := by
    have h1 : P *ᵥ (N *ᵥ v j) = N *ᵥ v j := by rw [Matrix.mulVec_mulVec, hPN]
    rw [hv, Matrix.mulVec_smul] at h1
    exact smul_right_injective _ hj h1
  have hquad_nonneg (w : n → ℝ) : 0 ≤ w ⬝ᵥ (P *ᵥ w) := by
    have : w ⬝ᵥ (P *ᵥ w) = (P *ᵥ w) ⬝ᵥ (P *ᵥ w) := by
      conv_lhs => rw [← hPP, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs.eq]
    rw [this]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hsq (j : n) : v j ⬝ᵥ ((N * N) *ᵥ v j) = hN.eigenvalues j ^ 2 := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, dotProduct_smul, dotProduct_smul, hnorm]
    simp [smul_eq_mul]; ring
  have htrP : P.trace = ∑ j, v j ⬝ᵥ (P *ᵥ v j) := trace_eq_sum_quad hN P
  have htrNN : (N * N).trace = ∑ j, v j ⬝ᵥ ((N * N) *ᵥ v j) := trace_eq_sum_quad hN (N * N)
  have htrN : N.trace = ∑ i, hN.eigenvalues i := by
    rw [hN.trace_eq_sum_eigenvalues]
    rfl
  clear_value v
  refine ⟨univ.filter (fun i => hN.eigenvalues i ≠ 0), ?_, ?_, ?_, ?_⟩
  · rw [htrP]
    calc ((#(univ.filter (fun i => hN.eigenvalues i ≠ 0)) : ℕ) : ℝ)
        = ∑ j ∈ univ.filter (fun i => hN.eigenvalues i ≠ 0), v j ⬝ᵥ (P *ᵥ v j) := by
          rw [Finset.cast_card]
          apply Finset.sum_congr rfl
          intro j hj
          rw [hfix j (mem_filter.mp hj).2, hnorm]
      _ ≤ ∑ j, v j ⬝ᵥ (P *ᵥ v j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hquad_nonneg _)
  · intro i hi
    have hb := hq (v i) (hfix i (mem_filter.mp hi).2)
    rw [hv, dotProduct_smul, smul_dotProduct, hnorm] at hb
    simp only [smul_eq_mul, mul_one] at hb
    constructor <;> nlinarith [hb.1, hb.2]
  · rw [htrN]
    exact Finset.sum_filter_ne_zero _
  · rw [htrNN]
    simp only [hsq]
    rw [Finset.sum_filter_of_ne]
    intro j _ hj h
    exact hj (by rw [h]; ring)

end RealStep

section Rational
open Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)

/-- `U = {x : M^2 x = 41 x, x ⊥ e, b, c}` over `ℚ`. -/
def Uq : Submodule ℚ (V → ℚ) where
  carrier := {x | (Mm G ℚ * Mm G ℚ) *ᵥ x = (41 : ℚ) • x ∧ evec z ℚ ⬝ᵥ x = 0 ∧
    bvec G z ℚ ⬝ᵥ x = 0 ∧ cvec G z ℚ ⬝ᵥ x = 0}
  add_mem' := by
    rintro x y ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mulVec_add, h1, k1, smul_add]
    · rw [dotProduct_add, h2, k2, add_zero]
    · rw [dotProduct_add, h3, k3, add_zero]
    · rw [dotProduct_add, h4, k4, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    rintro c x ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mulVec_smul, h1, smul_comm]
    · rw [dotProduct_smul, h2, smul_zero]
    · rw [dotProduct_smul, h3, smul_zero]
    · rw [dotProduct_smul, h4, smul_zero]

/-- The blue neighbourhood `Z0` of `z`. -/
def Z0 : Finset V := univ.filter (fun w => ab G z w = 1)

omit [Fintype V] in
theorem ab01 (w : V) : ab G z w = 0 ∨ ab G z w = 1 := by
  by_cases hw : w = z
  · subst hw; left; exact ab_self G w
  · rw [ab_of_ne G (Ne.symm hw)]; unfold ar; split_ifs <;> simp

variable (hV : Fintype.card V = 37) (hd : ∀ v, degR G v = 17 - ez z v)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G 7) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11)
include hV hd red blue

theorem Uq_invariant {x : V → ℚ} (hx : x ∈ Uq G z) : Mm G ℚ *ᵥ x ∈ Uq G z := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hsymm (y : V → ℚ) : y ⬝ᵥ (Mm G ℚ *ᵥ x) = (Mm G ℚ *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (Mm_symm G ℚ).eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mulVec_mulVec, show Mm G ℚ * Mm G ℚ * Mm G ℚ = Mm G ℚ * (Mm G ℚ * Mm G ℚ) from
      Matrix.mul_assoc _ _ _, ← mulVec_mulVec, h1, mulVec_smul]
  · rw [hsymm, Mm_e, add_dotProduct, smul_dotProduct, smul_dotProduct, h2, h4]; simp
  · rw [hsymm, Mm_b G z ℚ hV hd red blue, add_dotProduct, smul_dotProduct, smul_dotProduct, h3, h4]; simp
  · rw [hsymm, Mm_c G z ℚ hV hd red blue, add_dotProduct, add_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, h2, h3, h4]; simp

omit red blue in
theorem Z0_card : (Z0 G z).card = 20 := by
  have h := sum_ab G z
  rw [hV, hd] at h
  have h1 : (∑ w, ab G z w : ℤ) = 20 := by simp [ez] at h; linarith
  have h2 : (∑ w, ab G z w : ℤ) = ∑ w, (if ab G z w = 1 then 1 else 0 : ℤ) := by
    apply Finset.sum_congr rfl; intro w _
    rcases ab01 G z w with h | h <;> simp [h]
  rw [h2, Finset.sum_boole] at h1
  exact_mod_cast h1

theorem clean_le_Uq : cleanSupportSpace (Z0 G z) ≤ Uq G z := by
  rintro _ ⟨y, hy, rfl⟩
  set x := cleanExtend (Z0 G z) y with hxdef
  have hsupp (w : V) (hw : ab G z w = 0) : x w = 0 := by
    have : w ∉ Z0 G z := by simp [Z0, hw]
    simp [hxdef, cleanExtend, this]
  have hsum : ∑ w, x w = 0 := by rw [hxdef, sum_cleanExtend]; exact hy
  have he : evec z ℚ ⬝ᵥ x = 0 := by rw [dot_e]; exact hsupp z (ab_self G z)
  have hb : bvec G z ℚ ⬝ᵥ x = 0 := by
    rw [← hsum]
    simp only [bvec, dotProduct]
    apply Finset.sum_congr rfl; intro w _
    rcases ab01 G z w with h | h
    · rw [hsupp w h, h]; simp
    · rw [h]; simp
  have hc : cvec G z ℚ ⬝ᵥ x = 0 := by
    simp only [cvec, dotProduct]
    apply Finset.sum_eq_zero; intro w _
    by_cases ha : G.Adj z w
    · have hwz : w ≠ z := fun h => by subst h; exact G.irrefl ha
      have : ab G z w = 0 := by rw [ab_of_ne G (Ne.symm hwz), ar_eq_one G ha]; ring
      rw [hsupp w this, mul_zero]
    · rw [ar_eq_zero G ha]; simp
  refine ⟨?_, he, hb, hc⟩
  rw [Mm_sq_mulVec G z ℚ hV hd x hsum he hb, Tm_mulVec_Z0 G z ℚ hV hd red blue x hsupp]
  simp

/-- `k = dim U` is even and at least 20, and `M` has trace zero on `U`. -/
theorem Uq_facts :
    20 ≤ Module.finrank ℚ (Uq G z) ∧ Even (Module.finrank ℚ (Uq G z)) ∧
      LinearMap.trace ℚ (Uq G z) ((Mm G ℚ).mulVecLin.restrict
        (fun _ hx => Uq_invariant G z hV hd red blue hx)) = 0 := by
  let T := (Mm G ℚ).mulVecLin.restrict (fun _ hx => Uq_invariant G z hV hd red blue hx)
  have hT (x : Uq G z) : T (T x) = (41 : ℚ) • x := by
    apply Subtype.ext
    change Mm G ℚ *ᵥ (Mm G ℚ *ᵥ x.1) = (41 : ℚ) • x.1
    rw [mulVec_mulVec]
    exact x.2.1
  have hq := quadratic_trace_zero_and_even T (by norm_num : ¬ IsSquare (41 : ℚ)) hT
  have h19 : 19 ≤ Module.finrank ℚ (Uq G z) := by
    have hne : (Z0 G z).Nonempty := by
      rw [← Finset.card_pos, Z0_card G z hV hd]; norm_num
    have := Submodule.finrank_mono (clean_le_Uq G z hV hd red blue)
    rw [cleanSupportSpace_finrank _ hne, Z0_card G z hV hd] at this
    exact this
  refine ⟨?_, hq.2, hq.1⟩
  obtain ⟨r, hr⟩ := hq.2
  omega

end Rational

section Projector
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev dotForm : LinearMap.BilinForm ℚ (ι → ℚ) := dotProductBilin ℚ ℚ

omit [DecidableEq ι] in
private theorem dotForm_isCompl (U : Submodule ℚ (ι → ℚ)) :
    IsCompl U (dotForm.orthogonal U) := by
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := dotForm) ?_).mpr
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hx, horth⟩
    rw [dotProduct_self_eq_zero.mp (horth x hx)]
    exact Submodule.zero_mem _
  · intro x y heq
    exact (dotProduct_comm y x).trans heq

private theorem toMatrix'_isSymm_of_dot {F : Module.End ℚ (ι → ℚ)}
    (hF : ∀ x y, x ⬝ᵥ F y = y ⬝ᵥ F x) : (LinearMap.toMatrix' F).IsSymm := by
  ext i j
  simpa [LinearMap.toMatrix'_apply, single_dotProduct] using hF (Pi.single j 1) (Pi.single i 1)

/-- The orthogonal projection onto `U^⊥` for an invariant subspace `U` of a symmetric `M` with
`M^2 = 41` and trace zero on `U`. Adapted from `symmetric_trace_bound_of_square44` in
`LeapsInBounds/Proofs/BookRamsey611/CleanSpectralObstruction.lean` (PR 334). -/
theorem compl_projector (M : Matrix ι ι ℚ) (hM : M.IsSymm)
    (U : Submodule ℚ (ι → ℚ)) (hU : ∀ x ∈ U, M.mulVecLin x ∈ U)
    (hs : ∀ x ∈ U, M.mulVecLin (M.mulVecLin x) = (41 : ℚ) • x)
    (ht : LinearMap.trace ℚ U (M.mulVecLin.restrict hU) = 0) :
    ∃ B : Matrix ι ι ℚ, B.IsSymm ∧ B * B = B ∧ M * B = B * M ∧
      B.trace = (Fintype.card ι : ℚ) - Module.finrank ℚ U ∧
      (M * B).trace = M.trace ∧
      (M * M * B).trace = (M * M).trace - 41 * Module.finrank ℚ U ∧
      ∀ y, (∀ x ∈ U, x ⬝ᵥ y = 0) → B *ᵥ y = y := by
  let T := M.mulVecLin
  let U' := dotForm.orthogonal U
  let hc : IsCompl U U' := dotForm_isCompl U
  let P := U.projection U' hc
  let Q := U'.projection U hc.symm
  have hP (x : ι → ℚ) : P x ∈ U := Submodule.projection_apply_mem hc x
  have hQ (x : ι → ℚ) : Q x ∈ U' := Submodule.projection_apply_mem hc.symm x
  have hPQ (x : ι → ℚ) : P x + Q x = x := Submodule.projection_add_projection_eq_self hc x
  have horth (x y : ι → ℚ) : P x ⬝ᵥ Q y = 0 := hQ y _ (hP x)
  have hQU' (x : ι → ℚ) (hx : x ∈ U') : Q x = x :=
    Submodule.projection_apply_of_mem_left hc.symm hx
  have hT (x y : ι → ℚ) : x ⬝ᵥ T y = y ⬝ᵥ T x := hM.dotProduct_mulVec_comm
  have hTU' (x : ι → ℚ) (hx : x ∈ U') : T x ∈ U' := by
    intro y hy
    change y ⬝ᵥ T x = 0
    rw [hT, dotProduct_comm]
    exact hx _ (hU y hy)
  have hcomm (x : ι → ℚ) : Q (T x) = T (Q x) := by
    nth_rw 1 [← hPQ x]
    rw [map_add, map_add, Submodule.projection_apply_of_mem_right hc.symm (hU _ (hP x)),
      zero_add, hQU' _ (hTU' _ (hQ x))]
  have hQs (x y : ι → ℚ) : x ⬝ᵥ Q y = y ⬝ᵥ Q x := by
    calc
      x ⬝ᵥ Q y = Q x ⬝ᵥ Q y := by nth_rw 1 [← hPQ x]; rw [add_dotProduct, horth, zero_add]
      _ = Q y ⬝ᵥ Q x := dotProduct_comm _ _
      _ = y ⬝ᵥ Q x := by nth_rw 2 [← hPQ y]; rw [add_dotProduct, horth, zero_add]
  have hBs : (LinearMap.toMatrix' Q).IsSymm := toMatrix'_isSymm_of_dot hQs
  have hQsq : Q * Q = Q := Submodule.isIdempotentElem_projection hc.symm
  have hMT : LinearMap.toMatrix' T = M := LinearMap.toMatrix'_toLin' M
  have hQT : Q * T = T * Q := LinearMap.ext hcomm
  have htrL (F : Module.End ℚ (ι → ℚ)) :
      (LinearMap.toMatrix' F).trace = LinearMap.trace ℚ (ι → ℚ) F := by
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']
  have hsplit : T * P + T * Q = T := by
    rw [← mul_add, Submodule.projection_add_projection_eq_id hc]
    exact mul_one T
  have htraceP : LinearMap.trace ℚ (ι → ℚ) P = (Module.finrank ℚ U : ℚ) := by
    have hid : IsIdempotentElem P := Submodule.isIdempotentElem_projection hc
    rw [LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr hid)]
    exact congrArg (fun U : Submodule ℚ (ι → ℚ) => (Module.finrank ℚ U : ℚ))
      (Submodule.range_projection hc)
  have htraceTP : LinearMap.trace ℚ (ι → ℚ) (T * P) = 0 := by
    have hcomp : T * P = U.subtype ∘ₗ (T.restrict hU) ∘ₗ U.projectionOnto U' hc := rfl
    rw [hcomp, LinearMap.trace_comp_cycle, Submodule.projectionOnto_comp_subtype]
    exact ht
  have hTTP : T * T * P = (41 : ℚ) • P := LinearMap.ext (fun x => hs _ (hP x))
  have hTTQ : T * T * Q = T * T - (41 : ℚ) • P := by
    rw [show Q = LinearMap.id - P from Submodule.projection_eq_id_sub_projection hc]
    change T * T * (1 - P) = _
    rw [mul_sub, mul_one, hTTP]
  have htrT : M.trace = LinearMap.trace ℚ (ι → ℚ) T := by rw [← htrL, hMT]
  refine ⟨LinearMap.toMatrix' Q, hBs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_mul, hQsq]
  · rw [← hMT, ← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul, hQT]
  · rw [htrL]
    have he := congrArg (LinearMap.trace ℚ (ι → ℚ)) (Submodule.projection_add_projection_eq_id hc)
    rw [map_add, htraceP, LinearMap.trace_id] at he
    simp only [Module.finrank_fintype_fun_eq_card] at he
    linarith
  · have e1 : M * LinearMap.toMatrix' Q = LinearMap.toMatrix' (T * Q) := by
      rw [LinearMap.toMatrix'_mul, hMT]
    rw [e1, htrL, htrT]
    have he := congrArg (LinearMap.trace ℚ (ι → ℚ)) hsplit
    rwa [map_add, htraceTP, zero_add] at he
  · have e2 : M * M * LinearMap.toMatrix' Q = LinearMap.toMatrix' (T * T * Q) := by
      rw [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, hMT]
    have e3 : (M * M).trace = LinearMap.trace ℚ (ι → ℚ) (T * T) := by
      rw [← htrL, LinearMap.toMatrix'_mul, hMT]
    rw [e2, htrL, hTTQ, map_sub, map_smul, htraceP, smul_eq_mul, e3]
  · intro y hy
    rw [LinearMap.toMatrix'_mulVec]
    exact hQU' y (fun x hx => hy x hx)

end Projector

section Assembly
open Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)

/-- The orthogonal projection onto `W = span {e, b, c}`. -/
def PW : Matrix V V ℚ :=
  vecMulVec (evec z ℚ) (evec z ℚ) + (1 / 20 : ℚ) • vecMulVec (bvec G z ℚ) (bvec G z ℚ) +
    (1 / 16 : ℚ) • vecMulVec (cvec G z ℚ) (cvec G z ℚ)

theorem PW_mulVec (x : V → ℚ) :
    PW G z *ᵥ x = (evec z ℚ ⬝ᵥ x) • evec z ℚ + (1 / 20 : ℚ) • ((bvec G z ℚ ⬝ᵥ x) • bvec G z ℚ) +
      (1 / 16 : ℚ) • ((cvec G z ℚ ⬝ᵥ x) • cvec G z ℚ) := by
  simp only [PW, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

omit [Fintype V] in
theorem PW_symm : (PW G z)ᵀ = PW G z := by
  simp only [PW, transpose_add, transpose_smul, transpose_vecMulVec]

omit [Fintype V] in
theorem ones (v : V) : ez z v + ab G z v + ar G z v = 1 := by
  by_cases h : v = z
  · subst h; simp [ez, ab_self, ar_self]
  · rw [ab_of_ne G (Ne.symm h)]; simp [ez, h]

theorem mat_ext {A C : Matrix V V ℚ} (h : ∀ x, A *ᵥ x = C *ᵥ x) : A = C :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa only [Matrix.toLin'_apply] using h x)

theorem sum_eq_dots (x : V → ℝ) :
    ∑ v, x v = evec z ℝ ⬝ᵥ x + bvec G z ℝ ⬝ᵥ x + cvec G z ℝ ⬝ᵥ x := by
  simp only [dotProduct, evec, bvec, cvec, ← Finset.sum_add_distrib, ← add_mul]
  apply Finset.sum_congr rfl; intro v _
  have h : ((ez z v : ℤ) : ℝ) + ((ab G z v : ℤ) : ℝ) + ((ar G z v : ℤ) : ℝ) = 1 := by
    exact_mod_cast ones G z v
  rw [h, one_mul]

theorem trace_cast (A : Matrix V V ℚ) : ((Rat.castHom ℝ).mapMatrix A).trace = (A.trace : ℝ) := by
  simp [Matrix.trace]

theorem cast_kill (A : Matrix V V ℚ) (u : V → ℚ) (hu : A *ᵥ u = 0) :
    (Rat.castHom ℝ).mapMatrix A *ᵥ ((Rat.castHom ℝ) ∘ u) = 0 := by
  funext i
  have h := RingHom.map_mulVec (Rat.castHom ℝ) A u i
  rw [hu] at h
  change (A.map (Rat.castHom ℝ) *ᵥ _) i = 0
  rw [← h]; simp

omit [Fintype V] in
theorem evec_cast : (Rat.castHom ℝ) ∘ evec z ℚ = evec z ℝ := by funext v; simp [evec]
omit [Fintype V] in
theorem bvec_cast : (Rat.castHom ℝ) ∘ bvec G z ℚ = bvec G z ℝ := by funext v; simp [bvec]
omit [Fintype V] [DecidableEq V] in
theorem cvec_cast : (Rat.castHom ℝ) ∘ cvec G z ℚ = cvec G z ℝ := by funext v; simp [cvec]

theorem Mm_cast : (Rat.castHom ℝ).mapMatrix (Mm G ℚ) = Mm G ℝ := by
  ext u w; simp [Mm, Am, Matrix.one_apply, apply_ite]

variable (hV : Fintype.card V = 37) (hd : ∀ v, degR G v = 17 - ez z v)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G 7) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11)
include hV hd red blue

/-- The spectral case `16^1 17^36` is impossible. -/
theorem main : False := by
  obtain ⟨hk20, hkev, htrU⟩ := Uq_facts G z hV hd red blue
  obtain ⟨B, hBs, hBB, hMB, htrB, htrMB, htrMMB, hBfix⟩ :=
    compl_projector (Mm G ℚ) (Mm_symm G ℚ) (Uq G z)
      (fun x hx => Uq_invariant G z hV hd red blue hx)
      (fun x hx => by
        change Mm G ℚ *ᵥ (Mm G ℚ *ᵥ x) = _
        rw [mulVec_mulVec]; exact hx.1) htrU
  set k := Module.finrank ℚ (Uq G z) with hkdef
  -- dot products over `ℚ`
  have hee := dot_ee z ℚ
  have heb := dot_eb G z ℚ
  have hec := dot_ec G z ℚ
  have hbb := dot_bb G z ℚ hV hd
  have hcc := dot_cc G z ℚ hd
  have hbc := dot_bc G z ℚ hV hd red blue
  have hbe : bvec G z ℚ ⬝ᵥ evec z ℚ = 0 := by rw [dotProduct_comm, heb]
  have hce : cvec G z ℚ ⬝ᵥ evec z ℚ = 0 := by rw [dotProduct_comm, hec]
  have hcb : cvec G z ℚ ⬝ᵥ bvec G z ℚ = 0 := by rw [dotProduct_comm, hbc]
  have hMe := Mm_e G z ℚ
  have hMb := Mm_b G z ℚ hV hd red blue
  have hMc := Mm_c G z ℚ hV hd red blue
  -- `B` fixes `e`, `b`, `c`
  have hBe : B *ᵥ evec z ℚ = evec z ℚ :=
    hBfix _ (fun x hx => by rw [dotProduct_comm]; exact hx.2.1)
  have hBb : B *ᵥ bvec G z ℚ = bvec G z ℚ :=
    hBfix _ (fun x hx => by rw [dotProduct_comm]; exact hx.2.2.1)
  have hBc : B *ᵥ cvec G z ℚ = cvec G z ℚ :=
    hBfix _ (fun x hx => by rw [dotProduct_comm]; exact hx.2.2.2)
  have hsM (y x : V → ℚ) : y ⬝ᵥ (Mm G ℚ *ᵥ x) = (Mm G ℚ *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (Mm_symm G ℚ).eq]
  -- the projection `PW`
  have hBPW : B * PW G z = PW G z := mat_ext fun x => by
    rw [← mulVec_mulVec, PW_mulVec]
    simp only [mulVec_add, mulVec_smul, hBe, hBb, hBc]
  have hPWB : PW G z * B = PW G z := by
    calc PW G z * B = (PW G z)ᵀ * Bᵀ := by rw [PW_symm, hBs.eq]
      _ = (B * PW G z)ᵀ := (transpose_mul _ _).symm
      _ = PW G z := by rw [hBPW, PW_symm]
  have hPWPW : PW G z * PW G z = PW G z := mat_ext fun x => by
    have h1 := PW_mulVec G z x
    rw [← mulVec_mulVec, h1, PW_mulVec]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hee, heb, hec, hbe, hbb, hbc, hce,
      hcb, hcc]
    module
  have hMPW : Mm G ℚ * PW G z = PW G z * Mm G ℚ := mat_ext fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, PW_mulVec, PW_mulVec, hsM (evec z ℚ),
      hsM (bvec G z ℚ), hsM (cvec G z ℚ)]
    simp only [mulVec_add, mulVec_smul, hMe, hMb, hMc, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    module
  -- `P' = B - PW`
  set P' := B - PW G z with hP'def
  have hPs : P'.IsSymm := by
    unfold Matrix.IsSymm; rw [hP'def, transpose_sub, hBs.eq, PW_symm]
  have hPP : P' * P' = P' := by
    rw [hP'def]; simp only [sub_mul, mul_sub, hBB, hBPW, hPWB, hPWPW]; abel
  have hMP : Mm G ℚ * P' = P' * Mm G ℚ := by rw [hP'def, mul_sub, sub_mul, hMB, hMPW]
  have hPe : P' *ᵥ evec z ℚ = 0 := by
    rw [hP'def, sub_mulVec, hBe, PW_mulVec, hee, hbe, hce]; module
  have hPb : P' *ᵥ bvec G z ℚ = 0 := by
    rw [hP'def, sub_mulVec, hBb, PW_mulVec, heb, hbb, hcb]; module
  have hPc : P' *ᵥ cvec G z ℚ = 0 := by
    rw [hP'def, sub_mulVec, hBc, PW_mulVec, hec, hbc, hcc]; module
  have hNN : Mm G ℚ * P' * (Mm G ℚ * P') = Mm G ℚ * Mm G ℚ * P' := by
    calc Mm G ℚ * P' * (Mm G ℚ * P') = Mm G ℚ * (P' * Mm G ℚ) * P' := by
          simp only [Matrix.mul_assoc]
      _ = Mm G ℚ * (Mm G ℚ * P') * P' := by rw [hMP]
      _ = Mm G ℚ * Mm G ℚ * (P' * P') := by simp only [Matrix.mul_assoc]
      _ = Mm G ℚ * Mm G ℚ * P' := by rw [hPP]
  have hPN : P' * (Mm G ℚ * P') = Mm G ℚ * P' := by
    calc P' * (Mm G ℚ * P') = Mm G ℚ * P' * P' := by rw [← Matrix.mul_assoc, ← hMP]
      _ = Mm G ℚ * P' := by rw [Matrix.mul_assoc, hPP]
  have hNs : (Mm G ℚ * P').IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, hPs.eq, (Mm_symm G ℚ).eq, hMP]
  -- traces over `ℚ`
  have htrA : (Am G ℚ).trace = 0 := by simp [Matrix.trace, Am, ar_self]
  have htrAA : (Am G ℚ * Am G ℚ).trace = 628 := by
    simp only [Matrix.trace, Matrix.diag, Am_sq_apply, cRR_self, hd]
    push_cast
    rw [Finset.sum_sub_distrib]
    simp [ez, hV]
    norm_num
  have htrM : (Mm G ℚ).trace = 111 := by
    simp [Mm, trace_add, trace_smul, htrA, trace_one, hV]; norm_num
  have htrMM : (Mm G ℚ * Mm G ℚ).trace = 2845 := by
    rw [Mm_sq]; simp [trace_add, trace_sub, trace_smul, htrAA, htrA, trace_one, hV]; norm_num
  have htrPW : (PW G z).trace = 3 := by
    simp only [PW, trace_add, trace_smul, trace_vecMulVec, hee, hbb, hcc, smul_eq_mul]; norm_num
  have htrMPW : (Mm G ℚ * PW G z).trace = 39 := by
    simp only [PW, Matrix.mul_add, Matrix.mul_smul, mul_vecMulVec, trace_add, trace_smul,
      trace_vecMulVec, hMe, hMb, hMc, add_dotProduct, smul_dotProduct, smul_eq_mul, hee, hec,
      hbb, hbc, hce, hcb, hcc]
    norm_num
  have htrMMPW : (Mm G ℚ * Mm G ℚ * PW G z).trace = 1443 := by
    simp only [PW, Matrix.mul_add, Matrix.mul_smul, mul_vecMulVec, ← mulVec_mulVec, trace_add,
      trace_smul, trace_vecMulVec, hMe, hMb, hMc, mulVec_add, mulVec_smul, add_dotProduct,
      smul_dotProduct, smul_eq_mul, hee, heb, hec, hbe, hbb, hbc, hce, hcb, hcc]
    norm_num
  have hcardV : (Fintype.card V : ℚ) = 37 := by exact_mod_cast hV
  have trP : P'.trace = 34 - k := by
    rw [hP'def, trace_sub, htrB, htrPW, hcardV]; ring
  have trN : (Mm G ℚ * P').trace = 72 := by
    rw [hP'def, Matrix.mul_sub, trace_sub, htrMB, htrM, htrMPW]; norm_num
  have trNN : (Mm G ℚ * Mm G ℚ * P').trace = 1402 - 41 * k := by
    rw [hP'def, Matrix.mul_sub, trace_sub, htrMMB, htrMM, htrMMPW]; ring
  -- pass to `ℝ`
  let φ := (Rat.castHom ℝ).mapMatrix (m := V)
  have hφs (A : Matrix V V ℚ) (h : A.IsSymm) : (φ A).IsSymm := h.map _
  have hNH : (Mm G ℝ * φ P').IsHermitian := by
    rw [← Mm_cast, ← map_mul]
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact (hφs _ hNs).eq
  have hPPr : φ P' * φ P' = φ P' := by rw [← map_mul, hPP]
  have hPNr : φ P' * (Mm G ℝ * φ P') = Mm G ℝ * φ P' := by
    rw [← Mm_cast, ← map_mul, ← map_mul, hPN]
  have hkill (u : V → ℝ) (hu : φ P' *ᵥ u = 0) (v : V → ℝ) (hv : φ P' *ᵥ v = v) : u ⬝ᵥ v = 0 := by
    rw [← hv, dotProduct_mulVec, ← mulVec_transpose, (hφs _ hPs).eq, hu, zero_dotProduct]
  have hPre : φ P' *ᵥ evec z ℝ = 0 := by rw [← evec_cast]; exact cast_kill P' _ hPe
  have hPrb : φ P' *ᵥ bvec G z ℝ = 0 := by rw [← bvec_cast]; exact cast_kill P' _ hPb
  have hPrc : φ P' *ᵥ cvec G z ℝ = 0 := by rw [← cvec_cast]; exact cast_kill P' _ hPc
  have hsMR (y x : V → ℝ) : y ⬝ᵥ (Mm G ℝ *ᵥ x) = (Mm G ℝ *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (Mm_symm G ℝ).eq]
  have hq (v : V → ℝ) (hv : φ P' *ᵥ v = v) :
      33 * (v ⬝ᵥ v) ≤ ((Mm G ℝ * φ P') *ᵥ v) ⬝ᵥ ((Mm G ℝ * φ P') *ᵥ v) ∧
        ((Mm G ℝ * φ P') *ᵥ v) ⬝ᵥ ((Mm G ℝ * φ P') *ᵥ v) ≤ 49 * (v ⬝ᵥ v) := by
    have he := hkill _ hPre v hv
    have hb := hkill _ hPrb v hv
    have hc := hkill _ hPrc v hv
    have hsum : ∑ w, v w = 0 := by rw [sum_eq_dots G z, he, hb, hc]; ring
    have hNv : (Mm G ℝ * φ P') *ᵥ v = Mm G ℝ *ᵥ v := by rw [← mulVec_mulVec, hv]
    have hsq : (Mm G ℝ *ᵥ v) ⬝ᵥ (Mm G ℝ *ᵥ v) = 41 * (v ⬝ᵥ v) - 4 * (v ⬝ᵥ (Tm G ℝ *ᵥ v)) := by
      rw [← hsMR, mulVec_mulVec, Mm_sq_mulVec G z ℝ hV hd v hsum he hb, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hT := Tm_quad G z hV hd red blue v
    rw [hNv, hsq]
    constructor <;> linarith [hT.1, hT.2]
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := spectral_count hNH (hφs _ hPs) hPPr hPNr hq
  have etr1 : (φ P').trace = 34 - (k : ℝ) := by
    rw [trace_cast, trP]; push_cast; ring
  have etr2 : (Mm G ℝ * φ P').trace = 72 := by
    rw [← Mm_cast, ← map_mul, trace_cast, trN]; norm_num
  have etr3 : (Mm G ℝ * φ P' * (Mm G ℝ * φ P')).trace = 1402 - 41 * (k : ℝ) := by
    rw [← Mm_cast, ← map_mul, ← map_mul, hNN, trace_cast, trNN]; push_cast; ring
  rw [etr1] at hs1
  rw [etr2] at hs3
  rw [etr3] at hs4
  have hcard : #s + k ≤ 34 := by
    have h : ((#s + k : ℕ) : ℝ) ≤ 34 := by push_cast; linarith
    exact_mod_cast h
  exact trace_test s _ k hk20 hkev hcard hs2 hs3 hs4

end Assembly

end LeapsInBounds.Proofs.BookRamsey711P.Spectral16

namespace LeapsInBounds.Proofs.BookRamsey711P

open Finset LeapsInBounds.Proofs.BookRamseyGen

/-- No red-`B_7`-free, blue-`B_11`-free colouring of `K_37` has red degrees `16^1 17^36`. -/
theorem spectral16 (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj]
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G 7) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11)
    (deg : ∀ u, G.degree u = 16 ∨ G.degree u = 17)
    (one : #(Finset.univ.filter (fun u => G.degree u = 16)) = 1) : False := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp one
  have hdeg (v : Fin 37) : degR G v = (G.degree v : ℤ) := by
    rw [degR_card, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  have hd : ∀ v, degR G v = 17 - Spectral16.ez z v := by
    intro v
    have hv : v ∈ univ.filter (fun u => G.degree u = 16) ↔ v = z := by rw [hz]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [hdeg]
    unfold Spectral16.ez
    split_ifs with h
    · rw [hv.mpr h]; norm_num
    · rcases deg v with h' | h'
      · exact absurd (hv.mp h') h
      · rw [h']; norm_num
  exact Spectral16.main G z (by simp) hd red blue

end LeapsInBounds.Proofs.BookRamsey711P
