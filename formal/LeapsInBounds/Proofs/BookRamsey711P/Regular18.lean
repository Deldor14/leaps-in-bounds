module

public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic
import Mathlib.RingTheory.ZMod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# R(B_7, B_11) <= 37: the regular profile 18^37

If every vertex of a graph on 37 vertices with no red B_7 and no blue B_11 has degree 18, the budget identity
forces every codegree deficit to vanish, so the graph is srg(37,18,6,11). Over ZMod 53 the matrix
N = 2A + 5I - 14J satisfies N^2 = 0, but tr N = 37 * (5 - 14) = 38 (mod 53), which is a contradiction.

The deficit, parity and balance lemmas are copied from `LeapsInBounds.Proofs.BookRamseyGap34` (private there),
which extends Dai and Lin (arXiv:2606.07214) and Kalfus and Lidicky (arXiv:2606.05629). The nilpotent-trace step
follows Kalfus and Lidicky's Lean proof of R(B_8,B_10) = 37 (github.com/BLL4/RamseyB8B10) and upstream PR 334
(tre1d). The overall method for (7,11) follows PR 334.
-/

namespace LeapsInBounds.Proofs.BookRamsey711P
open Finset LeapsInBounds.BookRamsey

section Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def a (i j : V) : ℤ := if G.Adj i j then 1 else 0
def d (i : V) := ∑ j, a G i j
def c (i j : V) := ∑ k, a G i k * a G j k

omit [DecidableEq V] in
theorem count (i j : V) :
    c G i j = (#(univ.filter (fun k => G.Adj i k ∧ G.Adj j k)) : ℤ) := by
  simp only [c, a, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp_all

omit [DecidableEq V] in
theorem cap {m : ℕ} (avoid : ¬ HasBook G m) {i j} (edge : G.Adj i j) :
    c G i j < m := by
  rw [count]
  by_contra! h
  obtain ⟨s, hs, hm⟩ := exists_subset_card_eq (Nat.cast_le.mp h)
  exact avoid ⟨i, j, edge, s, hm, fun k hk => (mem_filter.mp (hs hk)).2⟩

theorem blue_count {i j : V} (ne : i ≠ j) (na : ¬ G.Adj i j) :
    c Gᶜ i j = Fintype.card V - (2 : ℤ) - d G i - d G j + c G i j := by
  have point (k : V) : a Gᶜ i k * a Gᶜ j k =
      1 - (if k = i then 1 else 0) - (if k = j then 1 else 0) -
      a G i k - a G j k + a G i k * a G j k := by
    by_cases hi : k = i
    · subst k; simp [a, SimpleGraph.compl_adj, ne, ne.symm, na, G.adj_comm j i]
    by_cases hj : k = j
    · subst k; simp [a, SimpleGraph.compl_adj, ne, ne.symm, na]
    simp only [a, SimpleGraph.compl_adj]
    split_ifs <;> simp_all
  simp [c, d, point, sum_add_distrib, sum_sub_distrib]
  ring

omit [DecidableEq V] in
theorem walk_sum : ∑ i, ∑ j, c G i j = ∑ k, d G k ^ 2 := by
  unfold c
  simp_rw [sum_comm (f := fun j k => a G _ k * a G j k), ← mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp_rw [show ∀ i, a G i k = a G k i by intro i; simp [a, G.adj_comm i k]]
  rw [← sum_mul, pow_two, d]

def budget (t b : ℤ) (i j : V) : ℤ :=
  (if j = i then d G i else 0) + t * a G i j +
  (d G i + d G j - b) * a Gᶜ i j

theorem blue_degree (i : V) : d Gᶜ i = Fintype.card V - 1 - d G i := by
  have point (j : V) : a Gᶜ i j = 1 - (if j = i then 1 else 0) - a G i j := by
    by_cases h : j = i
    · subst j; simp [a]
    by_cases e : G.Adj i j <;> simp [a, SimpleGraph.compl_adj, h, Ne.symm h, e]
  simp [d, point, sum_sub_distrib]

theorem budget_sum (t b : ℤ) : ∑ i, ∑ j, budget G t b i j =
    ∑ i, (d G i + t * d G i + (2*d G i - b) * d Gᶜ i) := by
  have swap : (∑ i, ∑ j, d G j * a Gᶜ i j) = ∑ i, d G i * d Gᶜ i := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    congr! 2 with i
    simp [d, a, Gᶜ.adj_comm _ i]
  unfold d at swap
  unfold budget
  simp only [sub_mul, add_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true, swap, ← mul_sum, d, two_mul]

end Rigidity

section Deficits
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def deficit (r : ℤ) (i j : V) := a G i j * (r - c G i j)

omit [LinearOrder V] in
theorem deficit_nn {r : ℕ} (avoid : ¬ HasBook G (r+1)) (i j : V) :
    0 ≤ deficit G r i j := by
  by_cases h : G.Adj i j
  · have := cap G avoid h
    simp [deficit, a, h]; omega
  · simp [deficit, a, h]

/-- The row counts each triangle through i twice, once in either orientation. -/
theorem row_parity (r : ℤ) (i : V) :
    (∑ j, deficit G r i j) % 2 = (d G i * r) % 2 := by
  let w (j k : V) := a G i j * (a G i k * a G j k)
  let half (j k : V) := if j < k then w j k else 0
  have split (j k : V) : w j k = half j k + half k j := by
    rcases lt_trichotomy j k with h | rfl | h
    · simp [half, h, h.not_gt]
    · simp [half, w, a]
    · simp [half, h, h.not_gt, w, a, G.adj_comm k j]; split_ifs <;> simp_all
  have walks : (∑ j, a G i j * c G i j) = 2 * ∑ j, ∑ k, half j k := by
    conv_lhs => simp only [c, mul_sum]
    change (∑ j, ∑ k, w j k) = _
    simp_rw [split, sum_add_distrib]
    rw [sum_comm (f := fun j k => half k j), two_mul]
  simp only [deficit, mul_sub, sum_sub_distrib, ← sum_mul, walks, d]
  omega

theorem slack_split (r b : ℤ) (i j : V) :
    budget G r (Fintype.card V - 2 - b) i j - c G i j =
      deficit G r i j + deficit Gᶜ b i j := by
  by_cases h : i = j
  · subst j
    have diag : c G i i = d G i := by unfold c d; congr 1; ext k; simp [a]
    simp [budget, deficit, a, diag]
  by_cases e : G.Adj i j
  · simp [budget, deficit, a, e, SimpleGraph.compl_adj, Ne.symm h]
  · rw [deficit, deficit, blue_count G h e]
    simp [budget, a, h, Ne.symm h, e, SimpleGraph.compl_adj]; ring

def row (r b : ℤ) (i : V) := (∑ j, deficit G r i j) + ∑ j, deficit Gᶜ b i j

theorem balance (r b : ℤ) :
    ∑ i, (row G r b i + (d G i ^ 2 -
      (d G i + r*d G i + (2*d G i - (Fintype.card V - 2 - b))*d Gᶜ i))) = 0 := by
  have split (i : V) : row G r b i =
      ∑ j, (budget G r (Fintype.card V - 2 - b) i j - c G i j) := by
    simp [row, slack_split, sum_add_distrib]
  simp_rw [split, sum_add_distrib, sum_sub_distrib, budget_sum, walk_sum]
  ring

/-- If the degree penalty plus row deficits vanishes only at the desired degree
and zero deficit, the global balance forces every pair to attain its budget. -/
-- An affine transform of the adjacency matrix, with a separate diagonal shift.
def affine (u v : ℤ) := Matrix.of (fun i j => u * a G i j + v)

omit [LinearOrder V] in
theorem affine_square (u v : ℤ) (i j : V) :
    (affine G u v * affine G u v) i j =
      u^2 * c G i j + u*v*(d G i + d G j) + Fintype.card V*v^2 := by
  rw [Matrix.mul_apply]
  have term (k : V) : affine G u v i k * affine G u v k j =
      u^2*(a G i k*a G j k) + u*v*a G i k + u*v*a G j k + v^2 := by
    simp only [affine, Matrix.of_apply]
    rw [show a G k j = a G j k by simp [a, G.adj_comm k j]]
    ring
  simp [term, sum_add_distrib, ← mul_sum, c, d]; ring


theorem zmod53_key : ((37 : ℕ) : ZMod 53) * -9 = 38 := by decide
theorem zmod53_ne : (38 : ZMod 53) ≠ 0 := by decide

theorem regular18 (size : Fintype.card V = 37) (red : ¬ HasBook G 7) (blue : ¬ HasBook Gᶜ 11)
    (deg : ∀ i, d G i = 18) : False := by
  -- every row deficit vanishes
  have bal := balance G 6 10
  have dc (i : V) : d Gᶜ i = 18 := by rw [blue_degree, size, deg]; norm_num
  simp only [deg, dc, size] at bal
  norm_num at bal
  have rowsum : ∀ i, row G 6 10 i = 0 := by
    have nn (i : V) : 0 ≤ row G 6 10 i :=
      add_nonneg (sum_nonneg fun j _ => deficit_nn G (r := 6) red i j)
        (sum_nonneg fun j _ => deficit_nn Gᶜ (r := 10) blue i j)
    intro i
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp bal i (mem_univ i)
  have sat (i j : V) : c G i j = budget G 6 (Fintype.card V - 2 - 10) i j := by
    have nn (j : V) := add_nonneg (deficit_nn G (r := 6) red i j) (deficit_nn Gᶜ (r := 10) blue i j)
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp
      (by rw [sum_add_distrib]; exact rowsum i) j (mem_univ j)
    have := slack_split G 6 10 i j
    push_cast at this z ⊢
    linarith
  -- N = 2A + 5I - 14J over the integers; N * N = 53 * (117 on the diagonal, 116 off it)
  let M := affine G 2 (-14) + (5 : ℤ) • (1 : Matrix V V ℤ)
  have sq (i j : V) : (M * M) i j = 53 * (if i = j then 117 else 116) := by
    simp only [M, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, affine_square, sat, size]
    simp only [budget, deg, affine, Matrix.of_apply]
    by_cases h : i = j
    · subst j; simp [a]
    · by_cases e : G.Adj i j <;> simp [a, SimpleGraph.compl_adj, h, Ne.symm h, e]
  have : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  let N := M.map (Int.castRingHom (ZMod 53))
  have nil : IsNilpotent N := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    change (M.map _) * (M.map _) = _
    rw [← Matrix.map_mul]
    ext i j
    simp only [Matrix.map_apply, sq, Matrix.zero_apply, map_mul, map_ofNat]
    rw [show (53 : ZMod 53) = 0 from rfl, zero_mul]
  have tr := (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have diag (i : V) : N i i = -9 := by
    change ((M i i : ℤ) : ZMod 53) = -9
    have : M i i = -9 := by
      simp only [M, affine, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.of_apply, a, G.loopless.irrefl, ite_false, smul_eq_mul]
      norm_num
    rw [this]; push_cast; rfl
  change ∑ i, N i i = 0 at tr
  simp only [diag, sum_const, card_univ, size, nsmul_eq_mul] at tr
  rw [zmod53_key] at tr
  exact zmod53_ne tr

end Deficits

/-- The regular case on `Fin 37`, stated with `SimpleGraph.degree`. -/
public theorem regular18_deg (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj] (red : ¬ HasBook G 7)
    (blue : ¬ HasBook Gᶜ 11) (deg : ∀ u, G.degree u = 18) : False := by
  refine regular18 G (by simp) red blue (fun i => ?_)
  rw [d, show (18 : ℤ) = (G.degree i : ℤ) by rw [deg i]; rfl, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  simp [a, sum_boole]

end LeapsInBounds.Proofs.BookRamsey711P
