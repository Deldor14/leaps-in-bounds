module

public import LeapsInBounds.Statements.SnakeInTheBox
import Archive.Sensitivity
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Taylor (2026, §5) applies Huang's induced-subgraph degree theorem to a snake:
in dimension at least five, any set occupying more than half of the cube
has a vertex with at least three neighbors inside the set. A vertex of an
induced path has at most two.

We use Mathlib's formalization of Huang's theorem by Reid Barton, Johan
Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis, and Patrick Massot.
-/

namespace LeapsInBounds.Proofs.SnakeHuang

open SnakeInTheBox
open Sensitivity

private theorem adjacent {n : ℕ} {u v : Q n} (h : v ∈ Q.adjacent u) : Adj u v := by
  obtain ⟨i, hi, unique⟩ := h
  apply Finset.card_eq_one.mpr
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hj => unique j hj, fun hj => hj ▸ hi⟩

/-- A snake in the (n+1)-cube with n ≥ 4 uses at most half the vertices. -/
public theorem upper (n : ℕ) (hn : 4 ≤ n) : UpperBound (n + 1) (2 ^ n - 1) := by
  classical
  intro L p hp
  let vertices := Finset.univ.image p
  let H : Set (Q (n + 1)) := ↑vertices
  have size : H.toFinset.card = L + 1 := by
    simp [H, vertices, Finset.card_image_of_injective _ hp.1]
  by_contra! h
  have large : 2 ^ n + 1 ≤ H.toFinset.card := by rw [size]; omega
  obtain ⟨q, hq, degree⟩ := huang_degree_theorem H (by
    simpa only [← Set.ncard_eq_toFinset_card'] using large)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show q ∈ vertices from hq)
  let prev : Fin (L + 1) := ⟨i.val - 1, by omega⟩
  let next : Fin (L + 1) := ⟨min (i.val + 1) L, by omega⟩
  have inside : (H ∩ Q.adjacent (p i)).toFinset ⊆ {p prev, p next} := by
    intro v hv
    obtain ⟨hmem, hedge⟩ := Set.mem_toFinset.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show v ∈ vertices from hmem)
    rcases (hp.2 i j).mp (adjacent hedge) with up | down
    · have eq : j = next := by apply Fin.ext; dsimp [next]; omega
      simp [eq]
    · have eq : j = prev := by apply Fin.ext; dsimp [prev]; omega
      simp [eq]
  have atMost : (H ∩ Q.adjacent (p i)).toFinset.card ≤ 2 :=
    (Finset.card_le_card inside).trans Finset.card_le_two
  have strict : (2 : ℝ) < Real.sqrt ((n : ℝ) + 1) := by
    apply Real.lt_sqrt_of_sq_lt
    have := (show (4 : ℝ) ≤ n by exact_mod_cast hn)
    linarith
  simp only [← Set.ncard_eq_toFinset_card'] at degree atMost
  exact (not_le_of_gt strict) (degree.trans (by exact_mod_cast atMost))

public theorem upper_nine : UpperBound 9 255 := upper 8 (by decide)

end LeapsInBounds.Proofs.SnakeHuang
