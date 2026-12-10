module

public import LeapsInBounds.Proofs.BookRamsey51031.NearFour
public import LeapsInBounds.Proofs.BookRamsey51031.NearFamilies
public import LeapsInBounds.Proofs.BookRamsey51031.NearSmall

/-!
# R(B_5, B_10) <= 31: the near-regular degree histograms

A graph on `31` vertices with no red `B_5` and no blue `B_10` does not have any of the `24` degree histograms
of `nearHists` (`near_all`). These are all histograms with degrees in `12..15` that pass the counting filters,
except the regular histogram `14^31`. Degrees are listed for the values `10, ..., 18`.

* `NearFour.lean`: three histograms with four vertices of degree different from `14`, by identity (C).
* `NearFamilies.lean`: eighteen histograms with at least ten tight vertices, by the tight-set theorem.
* `NearSmall.lean`: `13^2 14^29`, `13^4 14^27` and `13^4 14^25 15^2`, by universal vertices.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen

set_option linter.concreteInstances false

/-- The near-regular degree histograms other than `14^31`. -/
def nearHists : List (List ℕ) :=
  [[0, 0, 0, 0, 19, 12, 0, 0, 0],
   [0, 0, 0, 0, 21, 10, 0, 0, 0],
   [0, 0, 0, 0, 23, 8, 0, 0, 0],
   [0, 0, 0, 0, 25, 6, 0, 0, 0],
   [0, 0, 0, 1, 21, 9, 0, 0, 0],
   [0, 0, 0, 1, 23, 7, 0, 0, 0],
   [0, 0, 0, 1, 25, 5, 0, 0, 0],
   [0, 0, 0, 1, 27, 3, 0, 0, 0],
   [0, 0, 0, 2, 21, 8, 0, 0, 0],
   [0, 0, 0, 2, 23, 6, 0, 0, 0],
   [0, 0, 0, 2, 25, 4, 0, 0, 0],
   [0, 0, 0, 2, 27, 2, 0, 0, 0],
   [0, 0, 0, 2, 29, 0, 0, 0, 0],
   [0, 0, 0, 3, 23, 5, 0, 0, 0],
   [0, 0, 0, 3, 25, 3, 0, 0, 0],
   [0, 0, 0, 3, 27, 1, 0, 0, 0],
   [0, 0, 0, 4, 25, 2, 0, 0, 0],
   [0, 0, 0, 4, 27, 0, 0, 0, 0],
   [0, 0, 0, 6, 25, 0, 0, 0, 0],
   [0, 0, 0, 8, 23, 0, 0, 0, 0],
   [0, 0, 0, 10, 21, 0, 0, 0, 0],
   [0, 0, 1, 0, 30, 0, 0, 0, 0],
   [0, 0, 1, 4, 26, 0, 0, 0, 0],
   [0, 0, 1, 6, 24, 0, 0, 0, 0]]

theorem near_all (hv : List ℕ) (h : hv ∈ nearHists) : NoHist vals hv := by
  simp only [nearHists, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [no012, no019, no028, no040, no084, no092, no101, no112, no133, no140, no149, no157,
    no160, no180, no187, no192, no216, no218, no252, no270, no278, no315, no389, no402]

end LeapsInBounds.Proofs.BookRamsey51031
