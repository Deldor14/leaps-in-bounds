module

public import LeapsInBounds.Statements.Folding
import LeapsInBounds.Proofs.MapFoldingIntervals

namespace LeapsInBounds.Proofs.StampFoldingFourteen

open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals

private def table := (schedule (rules 1 14) 1 13).map (·.map packRule)

/-- The encoded frontier after inserting five stamps above the fixed first height. -/
private def prefixes : List ℕ :=
  [1193040, 2176080, 4268880, 2298960, 3282000, 4526640,
   5509680, 2310480, 3293520, 1323600, 3416400, 4399440,
   2311440, 3294480, 5387280, 3417360, 4400400, 1201200,
   2184240, 3428880, 4411920, 2442000, 4534800, 5517840]

private def completions (child : ℕ) := countGaps (table.drop 5) 6 child 16777216

private theorem subtotal_1193040 : completions 1193040 = 7501 := by decide +kernel
private theorem subtotal_2176080 : completions 2176080 = 3868 := by decide +kernel
private theorem subtotal_4268880 : completions 4268880 = 3474 := by decide +kernel
private theorem subtotal_2298960 : completions 2298960 = 2899 := by decide +kernel
private theorem subtotal_3282000 : completions 3282000 = 7167 := by decide +kernel
private theorem subtotal_4526640 : completions 4526640 = 4189 := by decide +kernel
private theorem subtotal_5509680 : completions 5509680 = 4958 := by decide +kernel
private theorem subtotal_2310480 : completions 2310480 = 4960 := by decide +kernel
private theorem subtotal_3293520 : completions 3293520 = 2561 := by decide +kernel
private theorem subtotal_1323600 : completions 1323600 = 4945 := by decide +kernel
private theorem subtotal_3416400 : completions 3416400 = 3795 := by decide +kernel
private theorem subtotal_4399440 : completions 4399440 = 5322 := by decide +kernel
private theorem subtotal_2311440 : completions 2311440 = 5322 := by decide +kernel
private theorem subtotal_3294480 : completions 3294480 = 3795 := by decide +kernel
private theorem subtotal_5387280 : completions 5387280 = 4945 := by decide +kernel
private theorem subtotal_3417360 : completions 3417360 = 2561 := by decide +kernel
private theorem subtotal_4400400 : completions 4400400 = 4960 := by decide +kernel
private theorem subtotal_1201200 : completions 1201200 = 4958 := by decide +kernel
private theorem subtotal_2184240 : completions 2184240 = 4189 := by decide +kernel
private theorem subtotal_3428880 : completions 3428880 = 7167 := by decide +kernel
private theorem subtotal_4411920 : completions 4411920 = 2899 := by decide +kernel
private theorem subtotal_2442000 : completions 2442000 = 3474 := by decide +kernel
private theorem subtotal_4534800 : completions 4534800 = 3868 := by decide +kernel
private theorem subtotal_5517840 : completions 5517840 = 7501 := by decide +kernel

/-- Each of the 24 six-stamp prefixes contributes its checked number of completions. -/
private theorem normalized_count : countGaps table 1 0 16 = 111278 := by
  have split := countGaps_split (table.take 5) (table.drop 5) 1 0 16
  rw [List.take_append_drop] at split
  have frontier_eq : frontier (table.take 5) 1 0 16 = prefixes := by decide +kernel
  have length_eq : (table.take 5).length = 5 := by decide +kernel
  rw [split, frontier_eq, length_eq]
  change (prefixes.map completions).sum = 111278
  simp only [prefixes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    subtotal_1193040, subtotal_2176080, subtotal_4268880, subtotal_2298960,
    subtotal_3282000, subtotal_4526640, subtotal_5509680, subtotal_2310480,
    subtotal_3293520, subtotal_1323600, subtotal_3416400, subtotal_4399440,
    subtotal_2311440, subtotal_3294480, subtotal_5387280, subtotal_3417360,
    subtotal_4400400, subtotal_1201200, subtotal_2184240, subtotal_3428880,
    subtotal_4411920, subtotal_2442000, subtotal_4534800, subtotal_5517840]
  decide

/-- Each normalized stack has fourteen cuts into a linear stack order. -/
public theorem upper_fourteen : StampUpperBound 14 1557892 := by
  exact Nat.le_of_eq (count_from_table 1 14 (by decide) (by decide)
    table 111278 1557892 rfl normalized_count (by decide))

end LeapsInBounds.Proofs.StampFoldingFourteen
