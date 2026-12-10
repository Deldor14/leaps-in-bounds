module

public import LeapsInBounds.Proofs.BookRamsey51031.CellDefs
public import LeapsInBounds.Proofs.BookRamsey51031.Regular14

/-!
# R(B_5, B_10) <= 31: the histogram closed by the modular trace obstruction

`14^31` is impossible by `regular14_deg`. It is restated here as a `NoHist` fact for the generic checker.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen Finset

theorem no14 : NoHist vals [0, 0, 0, 0, 31, 0, 0, 0, 0] := by
  intro G _ red blue _ hcount
  have h14 : univ.filter (fun u => G.degree u = 14) = univ := by
    apply eq_univ_of_card
    rw [show #(univ.filter (fun u => G.degree u = 14)) = 31 from hcount 4 (by decide)]
    rfl
  exact regular14_deg G red blue (fun i => filter_eq_self.mp h14 i (mem_univ i))

end LeapsInBounds.Proofs.BookRamsey51031
