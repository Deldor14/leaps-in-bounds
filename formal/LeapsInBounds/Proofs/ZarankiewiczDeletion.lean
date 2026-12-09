module

public import LeapsInBounds.Proofs.ZarankiewiczPairs
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczDeletion

open Finset Zarankiewicz ZarankiewiczPairs
open scoped BigOperators

variable {n : ℕ}

@[expose] public def remainingDegree (M : Fin (n+1) → Fin (n+1) → Bool) (r₀ c : Fin (n+1)) :=
  (univ.filter fun i : Fin n => c ∈ row M (r₀.succAbove i)).card

@[expose] public def remaining (M : Fin (n+1) → Fin (n+1) → Bool) (r₀ : Fin (n+1)) := ∑ i : Fin n, (row M (r₀.succAbove i)).card

public theorem remaining_columns (M : Fin (n+1) → Fin (n+1) → Bool) (r₀ : Fin (n+1)) :
    remaining M r₀ = ∑ c, remainingDegree M r₀ c := by
  simp only [remaining, remainingDegree, row, mem_filter, mem_univ, true_and, card_filter]
  rw [sum_comm]

public theorem delete_column {u : ℕ} (sq : UpperBound n 2 u) (M : Fin (n+1) → Fin (n+1) → Bool) (h : ¬ HasAllOnes 2 M) (r₀ j : Fin (n+1)) :
    remaining M r₀ ≤ remainingDegree M r₀ j + u := by
  let T (i k : Fin n) := M (r₀.succAbove i) (j.succAbove k)
  have ht : ¬ HasAllOnes 2 T := by
    rintro ⟨R,C,hR,hC,ha⟩
    refine h ⟨R.image r₀.succAbove, C.image j.succAbove, ?_, ?_, ?_⟩
    · simpa only [card_image_of_injective _ (@Fin.succAbove_right_injective _ r₀)] using hR
    · simpa only [card_image_of_injective _ (@Fin.succAbove_right_injective _ j)] using hC
    · intro r hr c hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
      exact ha i hi k hk
  have cap := sq T ht
  have sub : ∑ k : Fin n, remainingDegree M r₀ (j.succAbove k) = ones T := by
    rw [← sum_rows T]
    simp only [remainingDegree, row, card_filter, mem_filter, mem_univ, true_and, T]
    rw [sum_comm]
  rw [remaining_columns, Fin.sum_univ_succAbove _ j, sub]
  omega

/-- Upper bounds for all one-row deletions give an upper bound for the square. -/
public theorem of_row_deletions {k u : ℕ} (hu : (n+1)*k < n*(u+1))
    (M : Fin (n+1) → Fin (n+1) → Bool) (bound : ∀ r, remaining M r ≤ k) : ones M ≤ u := by
  have each (r : Fin (n+1)) : ones M ≤ (row M r).card + k := by
    have eq := (sum_rows M).symm.trans (Fin.sum_univ_succAbove _ r)
    exact eq.trans_le (Nat.add_le_add_left (bound r) _)
  have cap := sum_le_sum (s := (univ : Finset (Fin (n+1)))) (fun r _ => each r)
  simp only [sum_add_distrib, sum_rows, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at cap
  rw [Nat.add_mul, Nat.one_mul] at cap
  by_contra! hbig
  have := Nat.mul_le_mul_left n (show u + 1 ≤ ones M by omega)
  omega

end LeapsInBounds.Proofs.ZarankiewiczDeletion
