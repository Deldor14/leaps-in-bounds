module

public import LeapsInBounds.Proofs.BookRamseyGen.HistL

/-! # R(B_5, B_10) <= 31: the cell and its degree window

The light part of the former `Cell.lean`: the cell instance, the window `vals` and the weights `fs`, `ps`. The
531 admissible degree histograms and their completeness check are in `CellHists`. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen

instance cell : Cell := ⟨5, 10, 31, by decide, by decide, by decide, by decide⟩

/-- The degree window. -/
def vals : List ℕ := [10, 11, 12, 13, 14, 15, 16, 17, 18]

theorem vals_nodup : vals.Nodup := by decide

theorem vals_len : vals.length ≤ 15 := by decide

/-- The budget weights `f(d)` and the parity bits of the window. -/
def fs : List ℤ := [-50, -28, -12, -2, 2, 0, -8, -22, -42]
def ps : List ℤ := [0, 1, 0, 1, 0, 1, 0, 1, 0]

end LeapsInBounds.Proofs.BookRamsey51031
