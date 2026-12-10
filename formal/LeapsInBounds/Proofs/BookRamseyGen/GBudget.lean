module

public import LeapsInBounds.Proofs.BookRamseyGen.PhiRows

/-!
# R(B_m, B_n) <= N, generic cell: a separable degree budget from the weighted triangle inequality

With `λ = m - 1`, `μ = N - 6λ ≥ 0`, `d_u` red degrees, `c` red and `c'` blue codegrees, for every ordered pair `u ≠ v`
* on a red pair: `c (3 (d_u + d_v) - 2N - 6c) - 3 (λ - c)(N + 2c - d_u - d_v) = μ c + 3λ (d_u + d_v - N)`;
* on a blue pair: `-μ (n - 1 - c') = μ c - μ (n + 1 - N + d_u + d_v)`, since `c' = N - 2 - d_u - d_v + c`.

Summed over all ordered pairs, the left sides give `∑_u G₂(d_u)` (`sum_G2`) with
`G₂(d) = μ d (d - 1) + 3λ (2d² - N d) - μ ((n + 1 - N)(N - 1 - d) + 2d (N - 1 - d))`.
The first red term sums to at most `0` (`wtri`) and the other two are nonnegative, so `∑_u G₂(d_u) ≤ 0`
(`G2_budget`). This is the degree budget `∑_u G(d_u) ≤ 0` with `G₂ = 2G`; for `(3, 11, 28)`,
`G(d) = 30d² - 652d + 3456`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- `μ = N - 6λ`. -/
def muG : ℤ := NV - 6 * CR

/-- Twice the budget weight. -/
def G2 (d : ℤ) : ℤ :=
  muG * d * (d - 1) + 3 * CR * (2 * d ^ 2 - NV * d) -
    muG * (((Cell.n : ℤ) + 1 - NV) * (NV - 1 - d) + 2 * d * (NV - 1 - d))

section Graph
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

/-- The summand of an ordered pair. -/
def pairG (u v : Fin Cell.N) : ℤ :=
  ar G u v * cRR G u v * (3 * (degR G u + degR G v) - 2 * NV - 6 * cRR G u v) -
    ar G u v * (3 * ((CR : ℤ) - cRR G u v) * (NV + 2 * cRR G u v - degR G u - degR G v)) -
    ab G u v * (muG * ((CB : ℤ) - cBB G u v))

theorem pairG_eq (u v : Fin Cell.N) :
    pairG G u v = muG * cRR G u v - muG * (if u = v then degR G u else 0) + (3 * CR) * (ar G u v * degR G u) +
      (3 * CR) * (ar G u v * degR G v) - (3 * CR * NV) * ar G u v - (muG * ((Cell.n : ℤ) + 1 - NV)) * ab G u v -
      muG * (ab G u v * degR G u) - muG * (ab G u v * degR G v) := by
  have hN : (Fintype.card (Fin Cell.N) : ℤ) = NV := by simp [NV]
  have eCB : (CB : ℤ) = Cell.n - 1 := by have := Cell.n_pos; simp [CB]; omega
  by_cases e : u = v
  · subst e
    simp [pairG, ar_self, ab_self, cRR_self]
  by_cases adj : G.Adj u v
  · have a1 : ar G u v = 1 := by simp [ar, adj]
    have b0 : ab G u v = 0 := by simp [ab, ar, adj, Ne.symm e]
    simp only [pairG, a1, b0, e, ↓reduceIte, muG]
    ring
  · have a0 : ar G u v = 0 := by simp [ar, adj]
    have b1 : ab G u v = 1 := by simp [ab, ar, adj, Ne.symm e]
    have cb := (counts_blue G e adj).2.1
    rw [hN] at cb
    simp only [pairG, a0, b1, e, ↓reduceIte, eCB, muG]
    rw [show cBB G u v = cRR G u v - degR G u - degR G v - 2 + NV by linarith]
    ring

theorem sum_cRR_all : ∑ u, ∑ v, cRR G u v = ∑ u, degR G u ^ 2 := by
  simp only [sum_cRR]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← sum_mul, sq]
  congr 1
  simp only [degR]
  exact sum_congr rfl (fun u _ => ar_symm G u w)

theorem sum_ar_deg_all : ∑ u, ∑ v, ar G u v * degR G v = ∑ v, degR G v ^ 2 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_mul, sq]
  congr 1
  simp only [degR]
  exact sum_congr rfl (fun u _ => ar_symm G u v)

theorem sum_ab_deg_all : ∑ u, ∑ v, ab G u v * degR G v = ∑ v, degR G v * (NV - 1 - degR G v) := by
  have hN : (Fintype.card (Fin Cell.N) : ℤ) = NV := by simp [NV]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_mul, mul_comm]
  congr 1
  rw [← hN, ← sum_ab G v]
  exact sum_congr rfl (fun u _ => ab_symm G u v)

/-- The pair sum of one vertex. -/
theorem sum_pairG_row (u : Fin Cell.N) :
    ∑ v, pairG G u v = G2 (degR G u) + muG * ((∑ v, cRR G u v) - degR G u ^ 2) +
      (3 * CR) * ((∑ v, ar G u v * degR G v) - degR G u ^ 2) -
      muG * ((∑ v, ab G u v * degR G v) - degR G u * (NV - 1 - degR G u)) := by
  have hN : (Fintype.card (Fin Cell.N) : ℤ) = NV := by simp [NV]
  have s1 : ∑ v, ab G u v = NV - 1 - degR G u := by rw [sum_ab, hN]
  have s2 : ∑ v, ar G u v = degR G u := rfl
  have s3 : ∑ v, ar G u v * degR G u = degR G u * degR G u := by rw [← sum_mul, s2]
  have s4 : ∑ v, ab G u v * degR G u = (NV - 1 - degR G u) * degR G u := by rw [← sum_mul, s1]
  have s5 : ∑ v, (if u = v then degR G u else 0) = degR G u := by simp
  simp only [pairG_eq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [s1, s2, s3, s4, s5]
  simp only [G2, muG]
  ring

/-- The pair sum is the degree budget. -/
theorem sum_G2 : ∑ u, ∑ v, pairG G u v = ∑ u, G2 (degR G u) := by
  simp only [sum_pairG_row, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_cRR_all, sum_ar_deg_all, sum_ab_deg_all]
  ring

variable (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include red blue in
/-- The degree budget: `∑_u G₂(d_u) ≤ 0` when `N ≥ 6λ`. -/
theorem G2_budget (hμ : 0 ≤ muG) : ∑ u, G2 (degR G u) ≤ 0 := by
  have hN : (Fintype.card (Fin Cell.N) : ℤ) = NV := by simp [NV]
  rw [← sum_G2]
  have w := wtri G
  rw [hN] at w
  have X : ∀ u v, 0 ≤ ar G u v * (3 * ((CR : ℤ) - cRR G u v) * (NV + 2 * cRR G u v - degR G u - degR G v)) := by
    intro u v
    by_cases adj : G.Adj u v
    · have a1 : ar G u v = 1 := by simp [ar, adj]
      have c1 := cRR_le_CR G red blue adj
      have cb := (counts_red G (G.ne_of_adj adj) adj).2.1
      rw [hN] at cb
      have b0 : 0 ≤ cBB G u v := sum_nonneg (fun w _ => mul_nonneg (ab_nonneg' G u w) (ab_nonneg' G v w))
      have c0 : 0 ≤ cRR G u v := sum_nonneg (fun w _ => mul_nonneg (ar_nonneg' G u w) (ar_nonneg' G v w))
      rw [a1, one_mul]
      apply mul_nonneg (by linarith) (by linarith)
    · simp [ar, adj]
  have Y : ∀ u v, 0 ≤ ab G u v * (muG * ((CB : ℤ) - cBB G u v)) := by
    intro u v
    by_cases e : u = v
    · subst e; simp [ab_self]
    by_cases adj : G.Adj u v
    · simp [ab, ar, adj, Ne.symm e]
    · have b1 : ab G u v = 1 := by simp [ab, ar, adj, Ne.symm e]
      have := cBB_le_CB G red blue e adj
      rw [b1, one_mul]
      exact mul_nonneg hμ (by linarith)
  have sX := sum_nonneg (fun u (_ : u ∈ univ) => sum_nonneg (fun v (_ : v ∈ univ) => X u v))
  have sY := sum_nonneg (fun u (_ : u ∈ univ) => sum_nonneg (fun v (_ : v ∈ univ) => Y u v))
  simp only [pairG, sum_sub_distrib]
  linarith

end Graph

end LeapsInBounds.Proofs.BookRamseyGen
