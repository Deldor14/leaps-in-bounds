module

public import LeapsInBounds.Proofs.BookRamseyGen.States
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# R(B_m, B_n) <= N, generic cell: the basic facts used by the rule modules

Degrees as neighbour counts, symmetry and nonnegativity of the row deficits, the budget `∑ ρ = ∑ f(d)`, and the
statement `NoHist` that a degree histogram does not occur.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

section Gen
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Cell] [DecidableEq V] in
theorem degR_card (u : V) : degR G u = (#(univ.filter (fun w => G.Adj u w)) : ℤ) := by
  simp only [degR, ar, card_filter, Nat.cast_sum]
  apply sum_congr rfl; intro w _; split_ifs <;> simp

theorem tdef_symm (u v : V) : tdef G u v = tdef G v u := by
  have h1 : cRR G u v = cRR G v u := by simp only [cRR]; apply sum_congr rfl; intro w _; ring
  have h2 : cBB G u v = cBB G v u := by simp only [cBB]; apply sum_congr rfl; intro w _; ring
  simp only [tdef, h1, h2, ar_symm G u v, ab_symm G u v]

end Gen

omit [Cell] in
theorem degree_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    degR G u = (G.degree u : ℤ) := by
  rw [degR_card, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

section Budget
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The budget: summing the row deficits turns every cross term into a per-vertex term. -/
theorem rhoAct_total : ∑ u, rhoAct G u = ∑ u, ((CR : ℤ) * degR G u +
    (2 * degR G u + CB + 2 - Fintype.card V) * ((Fintype.card V : ℤ) - 1 - degR G u) -
    degR G u * (degR G u - 1)) := by
  simp only [rhoAct_formula, sum_sub_distrib, sum_add_distrib]
  have h1 : ∑ u, ∑ v, ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V) =
      ∑ u, (2 * degR G u + CB + 2 - Fintype.card V) * ((Fintype.card V : ℤ) - 1 - degR G u) := by
    have e : ∀ u v, ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V) =
        ab G u v * (degR G u + CB + 2 - Fintype.card V) + ab G u v * degR G v := by intros; ring
    simp only [e, sum_add_distrib]
    rw [sum_comm (f := fun u v => ab G u v * degR G v)]
    simp only [← sum_mul]
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro u _
    rw [show ∑ x, ab G x u = ∑ x, ab G u x from sum_congr rfl (fun x _ => ab_symm G x u), sum_ab]
    ring
  have h2 : ∑ u, ∑ w, ar G u w * (degR G w - 1) = ∑ w, degR G w * (degR G w - 1) := by
    rw [sum_comm]
    apply sum_congr rfl; intro w _
    rw [← sum_mul, show ∑ x, ar G x w = degR G w from sum_congr rfl (fun x _ => ar_symm G x w)]
  rw [h1, h2, ← sum_add_distrib, ← sum_sub_distrib]

end Budget

/-- The budget function of the cell: `f(d) = CR d + (2 d + CB + 2 - N)(N - 1 - d) - d (d - 1)`. -/
def fZ (d : ℤ) : ℤ := (CR : ℤ) * d + (2 * d + CB + 2 - NV) * (NV - 1 - d) - d * (d - 1)

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

theorem rhoAct_totalN : ∑ u, rhoAct G u = ∑ u, fZ (G.degree u) := by
  rw [rhoAct_total]
  apply sum_congr rfl; intro u _
  rw [degree_card]; simp only [fZ, NV, Fintype.card_fin]

theorem rhoAct_nonneg (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (u : Fin Cell.N) : 0 ≤ rhoAct G u :=
  sum_nonneg (fun v _ => tdef_nonneg G red blue u v)

/-- No graph of the cell (no red `B_m`, no blue `B_n`) has degree histogram `hv` over `vals`. -/
def NoHist (vals hv : List ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj], ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m →
    ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n → (∀ u, G.degree u ∈ vals) →
    (∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0) → False

end LeapsInBounds.Proofs.BookRamseyGen
