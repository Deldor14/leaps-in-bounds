module

public import LeapsInBounds.Proofs.BookRamseyGen.TightBridge
public import LeapsInBounds.Proofs.BookRamseyGen.TightLinAlg

/-!
# Book Ramsey cells: the tight-set theorem

Let `T` be a non-empty set of `t` tight vertices (degree `d0`, row deficit zero) of a graph of the cell, and let
`U` be the space of rational vectors supported on `T` with coordinate sum zero. By `Mz_sq`, `M^2 = κ` on `U` with
`κ = d0 - 2h + c^2`, and `U` and `M U` are orthogonal to the all-ones vector. If `κ` is not a rational square,
`tight_trace_bounds` applies: there is an even `m` (the dimension of `U + M U`) with `t - 1 <= m <= N - 1` and an
integer `z` (twice the number of red edges inside `T`) with `0 <= z <= t^2` such that, with `g = m - (t - 1)`,

* `((t - 1) c - z/t)^2 <= g (κ g - κ (t - 1) + t c^2 + z - (t c + z)^2 / t^2)`;
* `(tr M - s1/N)^2 <= (N - 1 - m) (tr M^2 - κ m - 2 s2/N + s1^2/N^2)`,

where `tr M = sigma + N c`, `tr M^2 = N (d0 + c^2) + (2c + 1) sigma + Q`, `s1 = 2 sigma + N (d0 + c)` and
`s2 = 4 Q + 4 (d0 + c) sigma + N (d0 + c)^2` (`tight_set_bounds`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset Matrix

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (d0 c h : ℤ)

/-- The sum of the squares of the degree excesses. -/
def Qsm : ℤ := ∑ u, dl G d0 u ^ 2

/-- The shifted adjacency matrix over the rationals. -/
def Mq : Matrix V V ℚ := fun u v => (Mz G d0 c u v : ℚ)

omit [Cell] in
theorem Mq_symm : (Mq G d0 c).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, Mq, Mz_symm G d0 c v u]

omit [Cell] in
theorem Mq_mul (u v : V) : (Mq G d0 c * Mq G d0 c) u v = (((Mz G d0 c * Mz G d0 c) u v : ℤ) : ℚ) := by
  simp only [Matrix.mul_apply, Mq, Int.cast_sum, Int.cast_mul]

omit [Cell] in
theorem Mq_one (u : V) : (Mq G d0 c *ᵥ fun _ => (1 : ℚ)) u = ((2 * dl G d0 u + d0 + c : ℤ) : ℚ) := by
  rw [← Mz_row G d0 c u]
  simp only [Matrix.mulVec, dotProduct, Mq, mul_one, Int.cast_sum]

/-- Twice the number of red edges inside `T`. -/
def edT (T : Finset V) : ℤ := ∑ i ∈ T, ∑ k ∈ T, ar G i k

omit [Cell] [Fintype V] [DecidableEq V] in
theorem edT_nonneg (T : Finset V) : 0 ≤ edT G T :=
  sum_nonneg (fun i _ => sum_nonneg (fun k _ => ar_nonneg' G i k))

omit [Cell] [Fintype V] [DecidableEq V] in
theorem edT_le (T : Finset V) : edT G T ≤ (#T : ℤ) ^ 2 := by
  have h : edT G T ≤ ∑ _i ∈ T, ∑ _k ∈ T, (1 : ℤ) :=
    sum_le_sum (fun i _ => sum_le_sum (fun k _ => ar_le_one G i k))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [pow_two]
  exact h

omit [Cell] [Fintype V] [DecidableEq V] in
theorem sum_indV {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) (f : α → ℚ) :
    ∑ i, indV T i * f i = ∑ i ∈ T, f i := by
  simp only [indV, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]

section Main
variable (hc : (CR : ℤ) + 2 * c = 2 * h) (hh : 2 * h = 2 * d0 + CB + 2 - Fintype.card V)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
  (T : Finset V) (hT : ∀ z ∈ T, Tight G d0 z)
include hc hh red blue hT

/-- `M^2 = κ` on the vectors supported on `T` with coordinate sum zero. -/
theorem Mq_sq_on (y : V → ℚ) (hsupp : ∀ v, v ∉ T → y v = 0) (hsum : ∑ v, y v = 0) :
    (Mq G d0 c * Mq G d0 c) *ᵥ y = ((d0 - 2 * h + c ^ 2 : ℤ) : ℚ) • y := by
  ext u
  have point : ∀ v, (Mq G d0 c * Mq G d0 c) u v * y v =
      (if u = v then ((d0 - 2 * h + c ^ 2 : ℤ) : ℚ) * y u else 0) + ((wz G d0 h u + h : ℤ) : ℚ) * y v := by
    intro v
    rw [Mq_mul, Mz_sq G d0 c h hc hh u v]
    by_cases hv : v ∈ T
    · have tv := hT v hv
      have dv : dl G d0 v = 0 := by simp [dl, tv.1]
      have t0 : tdef G u v = 0 := by rw [tdef_symm' G u v]; exact tv.row G d0 red blue u
      by_cases e : u = v
      · subst e
        simp only [ite_true, Ez, wz, dv, t0]
        push_cast
        ring
      · simp only [e, ite_false, wz, dv, t0]
        push_cast
        ring
    · have y0 := hsupp v hv
      by_cases e : u = v
      · subst e; simp [y0]
      · simp [e, y0]
  simp only [Matrix.mulVec, dotProduct, point, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, hsum,
    mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]

/-- The tight-set theorem: the two trace inequalities for a non-empty set `T` of tight vertices. -/
theorem tight_set_bounds (ht : 0 < #T) (hκ : ¬ IsSquare ((d0 - 2 * h + c ^ 2 : ℤ) : ℚ)) :
    ∃ (m : ℕ) (z : ℤ), Even m ∧ (#T : ℚ) - 1 ≤ m ∧ (m : ℚ) ≤ Fintype.card V - 1 ∧ 0 ≤ z ∧ z ≤ (#T : ℤ) ^ 2 ∧
      (((#T : ℚ) - 1) * c - z / #T) ^ 2 ≤
        ((m : ℚ) - (#T - 1)) * (((d0 - 2 * h + c ^ 2 : ℤ) : ℚ) * ((m : ℚ) - (#T - 1)) -
          ((d0 - 2 * h + c ^ 2 : ℤ) : ℚ) * (#T - 1) + #T * c ^ 2 + z - (#T * c + z) ^ 2 / (#T : ℚ) ^ 2) ∧
      ((sgm G d0 + Fintype.card V * c : ℤ) - ((2 * sgm G d0 + Fintype.card V * (d0 + c) : ℤ) : ℚ) /
          Fintype.card V) ^ 2 ≤
        ((Fintype.card V : ℚ) - 1 - m) *
          (((Fintype.card V * (d0 + c ^ 2) + (2 * c + 1) * sgm G d0 + Qsm G d0 : ℤ) : ℚ) -
            ((d0 - 2 * h + c ^ 2 : ℤ) : ℚ) * m -
            2 * ((4 * Qsm G d0 + 4 * (d0 + c) * sgm G d0 + Fintype.card V * (d0 + c) ^ 2 : ℤ) : ℚ) /
              Fintype.card V +
            ((2 * sgm G d0 + Fintype.card V * (d0 + c) : ℤ) : ℚ) ^ 2 / (Fintype.card V : ℚ) ^ 2) := by
  have t0 : (0 : ℚ) < #T := by positivity
  obtain ⟨z0, hz0⟩ := card_pos.mp ht
  have n0 : (Fintype.card V : ℚ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨z0⟩
    positivity
  set M := Mq G d0 c with hMdef
  set κ : ℚ := ((d0 - 2 * h + c ^ 2 : ℤ) : ℚ) with hκdef
  -- hypotheses of `tight_trace_bounds`
  have hsq : M * M * projT T = κ • projT T := by
    apply mat_ext
    intro x
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    exact Mq_sq_on G d0 c h hc hh red blue T hT _ (fun v hv => projT_supp T x hv) (projT_sum T ht x)
  have dT : ∀ i ∈ T, dl G d0 i = 0 := fun i hi => by simp [dl, (hT i hi).1]
  have hQe : projT T *ᵥ (fun _ => (1 : ℚ)) = 0 := by
    ext i
    rw [projT_mulVec]
    have : indV T ⬝ᵥ (fun _ => (1 : ℚ)) = #T := by simp [dotProduct, indV_sum]
    rw [this, div_self (ne_of_gt t0)]
    simp
  have hQMe : projT T *ᵥ (M *ᵥ fun _ => (1 : ℚ)) = 0 := by
    ext i
    rw [projT_mulVec]
    have e : ∀ k, indV T k * (M *ᵥ fun _ => (1 : ℚ)) k = indV T k * ((d0 + c : ℤ) : ℚ) := by
      intro k
      by_cases hk : k ∈ T
      · rw [hMdef, Mq_one, dT k hk]; simp
      · simp [indV, hk]
    have : indV T ⬝ᵥ (M *ᵥ fun _ => (1 : ℚ)) = #T * ((d0 + c : ℤ) : ℚ) := by
      simp only [dotProduct, e, ← sum_mul, indV_sum]
    rw [this, e i, mul_div_cancel_left₀ _ (ne_of_gt t0)]
    simp only [Pi.zero_apply]
    ring
  obtain ⟨m, hev, hlo, hhi, I, II⟩ := tight_trace_bounds M (projT T) (Mq_symm G d0 c) (projT_symm T)
    (projT_idem T ht) κ hκ hsq (fun _ => 1) (Fintype.card V) (by simp [dotProduct]) n0 hQe hQMe
  rw [projT_trace T ht] at hlo I
  refine ⟨m, edT G T, hev, hlo, hhi, edT_nonneg G T, edT_le G T, ?_, ?_⟩
  · -- the first inequality
    have Mdiag : ∀ i ∈ T, M i i = c := by
      intro i hi
      simp [hMdef, Mq, Mz, ar_self, dT i hi]
    have Moff : ∀ i k, i ≠ k → M i k = (ar G i k : ℚ) := by
      intro i k hik
      simp [hMdef, Mq, Mz, hik]
    have ea : indV T ⬝ᵥ M *ᵥ indV T = #T * c + edT G T := by
      have e1 : indV T ⬝ᵥ M *ᵥ indV T = ∑ i ∈ T, ∑ k ∈ T, M i k := by
        simp only [dotProduct, Matrix.mulVec]
        rw [sum_indV]
        apply sum_congr rfl; intro i _
        rw [← sum_indV T (fun k => M i k)]
        apply sum_congr rfl; intro k _; ring
      have e2 : ∀ i ∈ T, ∑ k ∈ T, M i k = c + ∑ k ∈ T, (ar G i k : ℚ) := by
        intro i hi
        rw [← add_sum_erase T _ hi, ← add_sum_erase T (fun k => (ar G i k : ℚ)) hi, Mdiag i hi, ar_self]
        simp only [Int.cast_zero, zero_add]
        congr 1
        apply sum_congr rfl; intro k hk
        exact Moff i k (Ne.symm (ne_of_mem_erase hk))
      rw [e1, sum_congr rfl e2, sum_add_distrib, sum_const, nsmul_eq_mul, edT]
      push_cast
      ring
    have eb : ∑ i, ∑ k, indV T i * indV T k * M i k ^ 2 = #T * (c : ℚ) ^ 2 + edT G T := by
      have e1 : ∑ i, ∑ k, indV T i * indV T k * M i k ^ 2 = ∑ i ∈ T, ∑ k ∈ T, M i k ^ 2 := by
        rw [← sum_indV T (fun i => ∑ k ∈ T, M i k ^ 2)]
        apply sum_congr rfl; intro i _
        rw [← sum_indV T (fun k => M i k ^ 2), mul_sum]
        apply sum_congr rfl; intro k _; ring
      have e2 : ∀ i ∈ T, ∑ k ∈ T, M i k ^ 2 = (c : ℚ) ^ 2 + ∑ k ∈ T, (ar G i k : ℚ) := by
        intro i hi
        rw [← add_sum_erase T _ hi, ← add_sum_erase T (fun k => (ar G i k : ℚ)) hi, Mdiag i hi, ar_self]
        simp only [Int.cast_zero, zero_add]
        congr 1
        apply sum_congr rfl; intro k hk
        rw [Moff i k (Ne.symm (ne_of_mem_erase hk))]
        rcases ar_zero_or_one G i k with a | a <;> simp [a]
      rw [e1, sum_congr rfl e2, sum_add_distrib, sum_const, nsmul_eq_mul, edT]
      push_cast
      ring
    have etr : (projT T * M).trace = ((#T : ℚ) - 1) * c - edT G T / #T := by
      rw [projT_trace_mul, ea, sum_indV, sum_congr rfl Mdiag, sum_const, nsmul_eq_mul]
      field_simp
      ring
    have equad := projT_trace_quad T M (Mq_symm G d0 c) ht
    rw [ea, eb] at equad
    rw [etr] at I
    have g0 : (0 : ℚ) ≤ (m : ℚ) - (#T - 1) := by linarith
    refine I.trans (mul_le_mul_of_nonneg_left ?_ g0)
    linarith
  · -- the second inequality
    have trM : M.trace = ((sgm G d0 + Fintype.card V * c : ℤ) : ℚ) := by
      simp only [Matrix.trace, Matrix.diag, hMdef, Mq, Mz, ar_self, ite_true, zero_add, sgm]
      push_cast
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    have trMM : (M * M).trace =
        ((Fintype.card V * (d0 + c ^ 2) + (2 * c + 1) * sgm G d0 + Qsm G d0 : ℤ) : ℚ) := by
      have p : ∀ u, (M * M) u u = ((d0 + c ^ 2 + (2 * c + 1) * dl G d0 u + dl G d0 u ^ 2 : ℤ) : ℚ) := by
        intro u
        rw [hMdef, Mq_mul, Mz_sq G d0 c h hc hh u u]
        have t0 : tdef G u u = 0 := by simp [tdef, ar_self, ab_self]
        simp only [ite_true, Ez, wz, t0]
        push_cast
        ring
      simp only [Matrix.trace, Matrix.diag, p, sgm, Qsm]
      push_cast
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      ring
    have s1 : (fun _ => (1 : ℚ)) ⬝ᵥ M *ᵥ (fun _ => (1 : ℚ)) =
        ((2 * sgm G d0 + Fintype.card V * (d0 + c) : ℤ) : ℚ) := by
      simp only [dotProduct, one_mul, hMdef, Mq_one, sgm]
      push_cast
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      ring
    have s2 : (M *ᵥ fun _ => (1 : ℚ)) ⬝ᵥ (M *ᵥ fun _ => (1 : ℚ)) =
        ((4 * Qsm G d0 + 4 * (d0 + c) * sgm G d0 + Fintype.card V * (d0 + c) ^ 2 : ℤ) : ℚ) := by
      have p : ∀ u, (M *ᵥ fun _ => (1 : ℚ)) u * (M *ᵥ fun _ => (1 : ℚ)) u =
          4 * (dl G d0 u : ℚ) ^ 2 + 4 * (d0 + c) * dl G d0 u + ((d0 : ℚ) + c) ^ 2 := by
        intro u
        rw [hMdef, Mq_one]
        push_cast
        ring
      simp only [dotProduct, p, sgm, Qsm]
      push_cast
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    rw [trM, trMM, s1, s2] at II
    exact_mod_cast II

end Main

end LeapsInBounds.Proofs.BookRamseyGen
