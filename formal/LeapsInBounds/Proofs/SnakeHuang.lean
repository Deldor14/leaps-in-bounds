module

public import LeapsInBounds.Statements.SnakeInTheBox
import Archive.Sensitivity
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Taylor (2026, §5) applies Huang's induced-subgraph degree theorem to a snake:
in dimension at least five, any set occupying more than half of the cube
has a vertex with at least three neighbors inside the set. A vertex of an
induced path has at most two, and the same is true of an induced cycle.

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

/-- An injectively enumerated set in the (n+1)-cube, n ≥ 4, occupies at
most half the cube if every member has at most two possible neighbors. -/
public theorem half_of_two_neighbors {n k : ℕ} (hn : 4 ≤ n) (p : Fin k → Fin (n + 1) → Bool)
    (inj : Function.Injective p)
    (two : ∀ i, ∃ a b : Fin k, ∀ j, Adj (p i) (p j) → j = a ∨ j = b) :
    k ≤ 2 ^ n := by
  classical
  let vertices := Finset.univ.image p
  let H : Set (Q (n + 1)) := ↑vertices
  have size : H.toFinset.card = k := by
    simp [H, vertices, Finset.card_image_of_injective _ inj]
  by_contra! h
  have large : 2 ^ n + 1 ≤ H.toFinset.card := by rw [size]; omega
  obtain ⟨q, hq, degree⟩ := huang_degree_theorem H (by
    simpa only [← Set.ncard_eq_toFinset_card'] using large)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show q ∈ vertices from hq)
  obtain ⟨a, b, near⟩ := two i
  have inside : (H ∩ Q.adjacent (p i)).toFinset ⊆ {p a, p b} := by
    intro v hv
    obtain ⟨hmem, hedge⟩ := Set.mem_toFinset.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show v ∈ vertices from hmem)
    rcases near j (adjacent hedge) with rfl | rfl <;> simp
  have atMost : (H ∩ Q.adjacent (p i)).toFinset.card ≤ 2 :=
    (Finset.card_le_card inside).trans Finset.card_le_two
  have strict : (2 : ℝ) < Real.sqrt ((n : ℝ) + 1) := by
    apply Real.lt_sqrt_of_sq_lt
    have := (show (4 : ℝ) ≤ n by exact_mod_cast hn)
    linarith
  simp only [← Set.ncard_eq_toFinset_card'] at degree atMost
  exact (not_le_of_gt strict) (degree.trans (by exact_mod_cast atMost))

/-- The path has one fewer edge than it has vertices. -/
public theorem upper (n : ℕ) (hn : 4 ≤ n) : UpperBound (n + 1) (2 ^ n - 1) := by
  intro L p hp
  suffices L + 1 ≤ 2 ^ n by omega
  apply half_of_two_neighbors hn p hp.1
  intro i
  refine ⟨⟨i.val - 1, by omega⟩, ⟨min (i.val + 1) L, by omega⟩, ?_⟩
  intro j hj
  rcases (hp.2 i j).mp hj with up | down
  · right; apply Fin.ext; change j.val = min (i.val + 1) L; omega
  · left; apply Fin.ext; change j.val = i.val - 1; omega

/-- A coil has as many edges as vertices. Its cyclic predecessor and successor
are the only two possible neighbors in its vertex set. -/
public theorem coil (n : ℕ) (hn : 4 ≤ n) : CoilUpperBound (n + 1) (2 ^ n) := by
  intro L c hc
  apply half_of_two_neighbors hn c hc.2.1
  have pos : 0 < L := by have := hc.1; omega
  intro i
  let prev : Fin L := ⟨if i.val = 0 then L - 1 else i.val - 1, by split <;> omega⟩
  let next : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ pos⟩
  refine ⟨prev, next, ?_⟩
  intro j hj
  rcases (hc.2.2 i j).mp hj with up | down
  · exact Or.inr (Fin.ext up.symm)
  · left
    apply Fin.ext
    by_cases h : j.val + 1 < L
    · rw [Nat.mod_eq_of_lt h] at down
      dsimp [prev]
      split <;> omega
    · have last : j.val + 1 = L := by omega
      rw [last, Nat.mod_self] at down
      change j.val = (if i.val = 0 then L - 1 else i.val - 1)
      rw [ite_eq_left down.symm]
      omega

public theorem upper_six : UpperBound 6 31 := upper 5 (by decide)
public theorem upper_seven : UpperBound 7 63 := upper 6 (by decide)
public theorem upper_eight : UpperBound 8 127 := upper 7 (by decide)
public theorem upper_nine : UpperBound 9 255 := upper 8 (by decide)
public theorem upper_ten : UpperBound 10 511 := upper 9 (by decide)

public theorem coil_six : CoilUpperBound 6 32 := coil 5 (by decide)
public theorem coil_seven : CoilUpperBound 7 64 := coil 6 (by decide)
public theorem coil_eight : CoilUpperBound 8 128 := coil 7 (by decide)
public theorem coil_nine : CoilUpperBound 9 256 := coil 8 (by decide)
public theorem coil_ten : CoilUpperBound 10 512 := coil 9 (by decide)

end LeapsInBounds.Proofs.SnakeHuang
