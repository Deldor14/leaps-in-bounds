module

public import LeapsInBounds.Proofs.BookRamseyGen.ModTraceCycle
public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Book Ramsey cells: from a regular graph to the matrices of the trace argument

Let `G` be a `k`-regular graph on `V` whose adjacent pairs have at most `lam` and whose non-adjacent pairs have at
most `mu` common neighbours. With the `0/1` adjacency matrix `A` and the deficiency matrix `D`
(`D u v = lam - codeg u v` on edges, `mu - codeg u v` on non-edges, `0` on the diagonal) we have, entrywise,
`A² = k I + lam A + mu (J - I - A) - D` (`adj_sq_apply`). Counting walks of length two from a vertex gives the row
sum `lam k + mu (N - 1 - k) - (k² - k)` of `D`, which is `2` under the counting identity
`mu (N - 1 - k) = k (k - lam - 1) + 2`; `D` is then symmetric, non-negative, has zero diagonal, so `TwoReg D`.
For `C = a A + b I` with `a (mu - lam) = 2 b` the term in `A` of `C²` cancels (`exists_matrices`).

The second part gives the two codegree bounds from the book hypotheses: a red edge has at most `m - 1` common red
neighbours when there is no red `B_m` (`red_codegree_le`), and in a `k`-regular graph a non-adjacent pair has at most
`2 k - (N - 1 - n)` common red neighbours when there is no blue `B_n` (`blue_codegree_le`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen.ModTrace
open Finset LeapsInBounds.BookRamsey

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- The `0/1` adjacency matrix over `ℤ`. -/
def adjZ : Matrix V V ℤ := Matrix.of (fun u v => if G.Adj u v then 1 else 0)

/-- The number of common neighbours, as an integer. -/
def codeg (u v : V) : ℤ := ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)

theorem codeg_eq_sum (u v : V) :
    codeg G u v = ∑ w, adjZ G u w * adjZ G w v := by
  rw [codeg, SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter, ← filter_and,
    natCast_card_filter]
  simp only [adjZ, Matrix.of_apply]
  apply sum_congr rfl
  intro w _
  by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp [h1, h2, G.adj_comm w v]

theorem codeg_symm (u v : V) : codeg G u v = codeg G v u := by
  simp [codeg, inter_comm]

theorem codeg_self (u : V) : codeg G u u = G.degree u := by
  simp [codeg, SimpleGraph.card_neighborFinset_eq_degree]

theorem adj_mul_self_apply (u v : V) : (adjZ G * adjZ G) u v = codeg G u v := by
  rw [codeg_eq_sum, Matrix.mul_apply]

omit [DecidableEq V] in
theorem adjZ_row (u : V) : ∑ v, adjZ G u v = G.degree u := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, natCast_card_filter]
  simp [adjZ]

omit [Fintype V] [DecidableEq V] in
theorem adjZ_self (u : V) : adjZ G u u = 0 := by simp [adjZ]

/-- The deficiency matrix: `lam - codeg` on edges, `mu - codeg` on non-edges, `0` on the diagonal. -/
def defect (lam mu : ℤ) : Matrix V V ℤ :=
  Matrix.of (fun u v => if u = v then 0 else if G.Adj u v then lam - codeg G u v else mu - codeg G u v)

theorem adj_sq_apply (k lam mu : ℤ) (hreg : ∀ v, (G.degree v : ℤ) = k) (u v : V) :
    (adjZ G * adjZ G) u v = k * (1 : Matrix V V ℤ) u v + lam * adjZ G u v +
      mu * (1 - (1 : Matrix V V ℤ) u v - adjZ G u v) - defect G lam mu u v := by
  rw [adj_mul_self_apply]
  by_cases huv : u = v
  · subst huv
    simp [defect, adjZ, codeg_self, hreg]
  · by_cases ha : G.Adj u v <;> simp [defect, adjZ, huv, ha]

theorem exists_matrices (k lam mu a b : ℤ)
    (hreg : ∀ v, (G.degree v : ℤ) = k)
    (hlam : ∀ u v, G.Adj u v → ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) ≤ lam)
    (hmu : ∀ u v, u ≠ v → ¬ G.Adj u v → ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) ≤ mu)
    (hs : mu * (Fintype.card V - 1 - k) = k * (k - lam - 1) + 2)
    (hab : a * (mu - lam) = 2 * b) :
    ∃ C D : Matrix V V ℤ, (∀ u v, C u v = C v u) ∧ (∀ v, ∑ u, C v u = a * k + b) ∧ TwoReg D ∧
      C * C = (a ^ 2 * (k - mu) + b ^ 2) • (1 : Matrix V V ℤ) + (a ^ 2 * mu) • Matrix.of (fun _ _ => (1 : ℤ)) -
        a ^ 2 • D ∧
      C.trace = b * Fintype.card V := by
  set A := adjZ G
  set D := defect G lam mu
  have hA (u v : V) : A u v = A v u := by simp [A, adjZ, G.adj_comm]
  have hrowA (u : V) : ∑ v, A u v = k := by rw [adjZ_row, hreg]
  have hsq : ∀ u v, (A * A) u v = k * (1 : Matrix V V ℤ) u v + lam * A u v +
      mu * (1 - (1 : Matrix V V ℤ) u v - A u v) - D u v := adj_sq_apply G k lam mu hreg
  refine ⟨a • A + b • (1 : Matrix V V ℤ), D, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    by_cases huv : u = v
    · subst huv; rfl
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hA u v, huv,
        Ne.symm huv, ↓reduceIte]
  · intro v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hrowA,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  · refine ⟨fun u v => ?_, fun v => by simp [D, defect], fun u v => ?_, fun v => ?_⟩
    · by_cases huv : u = v
      · subst huv; rfl
      · simp [D, defect, huv, Ne.symm huv, G.adj_comm u v, codeg_symm G u v]
    · by_cases huv : u = v
      · simp [D, defect, huv]
      · by_cases ha : G.Adj u v
        · simpa [D, defect, huv, ha, codeg] using hlam u v ha
        · simpa [D, defect, huv, ha, codeg] using hmu u v huv ha
    · -- `D v u = k δ + lam A + mu (1 - δ - A) - (A²) v u`; sum over `u`
      have hD (u : V) : D v u = k * (1 : Matrix V V ℤ) v u + lam * A v u +
          mu * (1 - (1 : Matrix V V ℤ) v u - A v u) - (A * A) v u := by
        rw [hsq v u]; ring
      have hsqrow : ∑ u, (A * A) v u = k * k := by
        simp only [Matrix.mul_apply]
        rw [sum_comm]
        simp_rw [← mul_sum, hrowA, ← sum_mul, hrowA]
      simp only [hD, sum_sub_distrib, sum_add_distrib, ← mul_sum, hsqrow, hrowA, Matrix.one_apply,
        sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, mul_one]
      linear_combination hs
  · ext u v
    have e : (a • A + b • (1 : Matrix V V ℤ)) * (a • A + b • (1 : Matrix V V ℤ)) =
        (a ^ 2) • (A * A) + (2 * a * b) • A + (b ^ 2) • (1 : Matrix V V ℤ) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      module
    rw [e]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hsq]
    have hab' : a ^ 2 * (lam - mu) + 2 * a * b = 0 := by linear_combination (-a) * hab
    linear_combination (A u v) * hab'
  · have h0 : Matrix.trace A = 0 := by simp [Matrix.trace, A, adjZ]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h0, Matrix.trace_one, smul_eq_mul, smul_eq_mul]
    ring

end Graph

section Books
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- No red `B_m`: a red edge has at most `m - 1` common red neighbours. -/
theorem red_codegree_le {m : ℕ} (avoid : ¬ HasBook G m) {u v : V} (huv : G.Adj u v) :
    ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) ≤ m - 1 := by
  by_contra! h
  have hm : m ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq hm
  refine avoid ⟨u, v, huv, s, hcard, fun w hw => ?_⟩
  have := hs hw
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at this
  exact this

/-- Common neighbours in the complement of a non-adjacent pair: `N - 2 - d_u - d_v + codeg`. -/
theorem compl_codegree {u v : V} (hne : u ≠ v) (hn : ¬ G.Adj u v) :
    ((Gᶜ.neighborFinset u ∩ Gᶜ.neighborFinset v).card : ℤ) =
      Fintype.card V - 2 - G.degree u - G.degree v + (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have key (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V) :
      ((H.neighborFinset x ∩ H.neighborFinset y).card : ℤ) =
        ∑ w, (if H.Adj x w then (1 : ℤ) else 0) * (if H.Adj y w then 1 else 0) := by
    rw [SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter, ← filter_and,
      natCast_card_filter]
    apply sum_congr rfl
    intro w _
    by_cases h1 : H.Adj x w <;> by_cases h2 : H.Adj y w <;> simp [h1, h2]
  have deg (x : V) : (G.degree x : ℤ) = ∑ w, (if G.Adj x w then (1 : ℤ) else 0) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, natCast_card_filter]
  have point (w : V) : (if Gᶜ.Adj u w then (1 : ℤ) else 0) * (if Gᶜ.Adj v w then 1 else 0) =
      1 - (if w = u then 1 else 0) - (if w = v then 1 else 0) -
        (if G.Adj u w then 1 else 0) - (if G.Adj v w then 1 else 0) +
        (if G.Adj u w then 1 else 0) * (if G.Adj v w then 1 else 0) := by
    have hn' : ¬ G.Adj v u := fun h => hn h.symm
    by_cases hu : w = u
    · subst w; simp [SimpleGraph.compl_adj, hne, hn']
    by_cases hv : w = v
    · subst w; simp [SimpleGraph.compl_adj, Ne.symm hne, hn]
    have hu' : u ≠ w := Ne.symm hu
    have hv' : v ≠ w := Ne.symm hv
    by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp [SimpleGraph.compl_adj, h1, h2, hu, hv, hu', hv']
  rw [key, key, deg, deg]
  simp only [point, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  ring

/-- No blue `B_n` in a `k`-regular graph: a non-adjacent pair has at most `2 k - (N - 1 - n)` common red
neighbours. -/
theorem blue_codegree_le {n : ℕ} {k : ℤ} (avoid : ¬ HasBook Gᶜ n) (hreg : ∀ v, (G.degree v : ℤ) = k)
    {u v : V} (hne : u ≠ v) (hn : ¬ G.Adj u v) :
    ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) ≤ 2 * k - (Fintype.card V - 1 - n) := by
  have hb := red_codegree_le Gᶜ avoid (u := u) (v := v) ((SimpleGraph.compl_adj G u v).mpr ⟨hne, hn⟩)
  rw [compl_codegree G hne hn, hreg, hreg] at hb
  linarith

end Books

end LeapsInBounds.Proofs.BookRamseyGen.ModTrace
