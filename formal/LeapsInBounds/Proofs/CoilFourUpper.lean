module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.CoilFromSnake
import LeapsInBounds.Proofs.SnakeFourUpper
import Mathlib.Data.Fintype.Pi

/-! Kautz's upper bound for induced cycles in the 4-cube. -/

namespace LeapsInBounds.Proofs.CoilFourUpper

open SnakeInTheBox

/-- Deleting the last vertex of a coil on k+3 vertices gives a snake of k+1 edges. -/
public theorem delete_last {n k : ℕ} {c : Fin (k + 3) → Fin n → Bool}
    (hc : IsCoil c) : IsSnake (fun i : Fin (k + 2) => c (i.castLE (by omega))) :=
  CoilFromSnake.delete_last hc

private theorem edge_flips : ∀ u v : Fin 4 → Bool,
    hammingDist u v = 1 → CoilFromSnake.color v = !(CoilFromSnake.color u) := by
  decide +kernel

/-- Every induced cycle in the 4-cube has at most 8 edges. -/
public theorem upper : CoilUpperBound 4 8 :=
  CoilFromSnake.upper (k := 3) SnakeFourUpper.upper CoilFromSnake.color edge_flips

end LeapsInBounds.Proofs.CoilFourUpper
