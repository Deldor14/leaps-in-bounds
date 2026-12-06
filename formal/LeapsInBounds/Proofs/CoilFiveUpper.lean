module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.CoilFromSnake
import LeapsInBounds.Proofs.SnakeFiveUpper
import Mathlib.Data.Fintype.Pi

/-! Kautz's upper bound for induced cycles in the 5-cube. -/

namespace LeapsInBounds.Proofs.CoilFiveUpper

open SnakeInTheBox

private theorem edge_flips : ∀ u v : Fin 5 → Bool,
    hammingDist u v = 1 → CoilFromSnake.color v = !(CoilFromSnake.color u) := by
  decide +kernel

/-- Every induced cycle in the 5-cube has at most 14 edges. -/
public theorem upper : CoilUpperBound 5 14 :=
  CoilFromSnake.upper (k := 6) SnakeFiveUpper.upper CoilFromSnake.color edge_flips

end LeapsInBounds.Proofs.CoilFiveUpper
