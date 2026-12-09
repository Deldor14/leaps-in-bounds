module

public import LeapsInBounds.Proofs.BookRamsey711P.Cell
public import LeapsInBounds.Proofs.BookRamsey711P.Regular18
public import LeapsInBounds.Proofs.BookRamsey711P.Spectral16

/-!
# R(B_7, B_11) <= 37: the two histograms closed by spectral arguments

`18^37` is impossible by the strongly regular spectral argument mod 53 (`regular18_deg`; the nilpotent-trace step
follows Kalfus and Lidicky's proof of R(B_8,B_10) = 37 and upstream PR 334 by tre1d), and `16^1 17^36` by the
trace test `spectral16` (in the style of PR 334). Both are restated here as `NoHist` facts for the generic checker.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711P
open LeapsInBounds.Proofs.BookRamseyGen Finset

theorem no000 : NoHist vals [0, 0, 0, 0, 37, 0, 0] := by
  intro G _ red blue _ hcount
  have h18 : univ.filter (fun u => G.degree u = 18) = univ := by
    apply eq_univ_of_card
    rw [show #(univ.filter (fun u => G.degree u = 18)) = 37 from hcount 4 (by decide)]
    rfl
  exact regular18_deg G red blue
    (fun i => filter_eq_self.mp h18 i (mem_univ i))

theorem no122 : NoHist vals [0, 0, 1, 36, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  refine spectral16 G red blue (fun u => ?_) (hcount 2 (by decide))
  have pos : ∀ i < 7, G.degree u = vals.getD i 0 → 0 < [0, 0, 1, 36, 0, 0, 0].getD i 0 := by
    intro i hi e
    rw [← hcount i hi]
    exact card_pos.mpr ⟨u, by simp [e]⟩
  have hmem := hdeg u
  simp only [vals, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · exact absurd (pos 0 (by decide) h) (by decide)
  · exact absurd (pos 1 (by decide) h) (by decide)
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (pos 4 (by decide) h) (by decide)
  · exact absurd (pos 5 (by decide) h) (by decide)
  · exact absurd (pos 6 (by decide) h) (by decide)

end LeapsInBounds.Proofs.BookRamsey711P
