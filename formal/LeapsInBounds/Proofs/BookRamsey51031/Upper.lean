module

public import LeapsInBounds.Proofs.BookRamsey51031.CellHists
public import LeapsInBounds.Proofs.BookRamsey51031.Near
public import LeapsInBounds.Proofs.BookRamsey51031.NearPlain
public import LeapsInBounds.Proofs.BookRamsey51031.NearWindow
public import LeapsInBounds.Proofs.BookRamsey51031.No053
public import LeapsInBounds.Proofs.BookRamsey51031.Special14
public import LeapsInBounds.Proofs.BookRamseyGen.HistAcc

/-!
# R(B_5, B_10) <= 31: assembly

`CellHists.hist_ok` shows that every graph of the cell has one of the `531` degree histograms of `hists`. Each
of them is excluded by one of:

* `plainCheck` (`381` histograms, plain counting of the row deficits, `plain_sound`);
* `windowCheck` (`124` histograms, degrees in `12..16`, the tight-set theorem, `window_sound`);
* `near_all` (`24` near-regular histograms, the tight-set theorem and universal vertices);
* `no14` (`14^31`, the modular trace obstruction);
* the four histograms of `certHists` (`No053`: a tight vertex and its neighbours of degree `15`).

`covered_all` checks that every histogram of `hists` passes one of the two checks or is in one of the lists, by
nine kernel evaluations of at most `60` histograms each (`covered_0`, ..., `covered_8`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen

/-- The four histograms of `No053`: `14^27 15^4`, `14^29 15^2`, `13 14^29 15` and `12 13 14^28 15`. -/
def certHists : List (List ℕ) :=
  [[0, 0, 0, 0, 27, 4, 0, 0, 0], [0, 0, 0, 0, 29, 2, 0, 0, 0], [0, 0, 0, 1, 29, 1, 0, 0, 0],
   [0, 0, 1, 1, 28, 1, 0, 0, 0]]

/-- The histogram passes one of the checks or is in one of the lists of excluded histograms. -/
def covered (hv : List ℕ) : Bool :=
  plainCheck hv || windowCheck hv || nearHists.contains hv || hv == [0, 0, 0, 0, 31, 0, 0, 0, 0] ||
    certHists.contains hv

theorem all_of_split {α : Type*} {p : α → Bool} (l : List α) (a n : ℕ)
    (h1 : ((l.drop a).take n).all p = true) (h2 : (l.drop (a + n)).all p = true) :
    (l.drop a).all p = true := by
  rw [← List.take_append_drop n (l.drop a), List.all_append, h1, List.drop_drop]
  simp [h2]

theorem covered_0 : ((hists.drop 0).take 60).all covered = true := by decide +kernel

theorem covered_1 : ((hists.drop 60).take 60).all covered = true := by decide +kernel

theorem covered_2 : ((hists.drop 120).take 60).all covered = true := by decide +kernel

theorem covered_3 : ((hists.drop 180).take 60).all covered = true := by decide +kernel

theorem covered_4 : ((hists.drop 240).take 60).all covered = true := by decide +kernel

theorem covered_5 : ((hists.drop 300).take 60).all covered = true := by decide +kernel

theorem covered_6 : ((hists.drop 360).take 60).all covered = true := by decide +kernel

theorem covered_7 : ((hists.drop 420).take 60).all covered = true := by decide +kernel

theorem covered_8 : (hists.drop 480).all covered = true := by decide +kernel

theorem covered_all : hists.all covered = true := by
  have h := all_of_split _ 0 60 covered_0
    (all_of_split _ 60 60 covered_1
    (all_of_split _ 120 60 covered_2
    (all_of_split _ 180 60 covered_3
    (all_of_split _ 240 60 covered_4
    (all_of_split _ 300 60 covered_5
    (all_of_split _ 360 60 covered_6 (all_of_split _ 420 60 covered_7 (covered_8))))))))
  simpa using h

theorem certs_ok : ∀ hv ∈ certHists, NoHist vals hv := by
  intro hv h
  simp only [certHists, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  exacts [no053, no063, no117, no341]

/-- `R(B_5, B_10) <= 31`. -/
theorem upper : LeapsInBounds.BookRamsey.UpperBound 5 10 31 :=
  upper_of_acc vals fs ps 2 hists hist_ok (fun hv h => by
    have hcov := List.all_eq_true.mp covered_all hv h
    simp only [covered, Bool.or_eq_true, List.elem_iff, beq_iff_eq] at hcov
    rcases hcov with (((hp | hw) | hn) | h14) | hcert
    · exact plain_sound hv hp
    · exact window_sound hv hw
    · exact near_all hv hn
    · rw [h14]; exact no14
    · exact certs_ok hv hcert)

end LeapsInBounds.Proofs.BookRamsey51031
