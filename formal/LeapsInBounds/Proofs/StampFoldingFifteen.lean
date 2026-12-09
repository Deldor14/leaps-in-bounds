module

public import LeapsInBounds.Statements.Folding
import LeapsInBounds.Proofs.MapFoldingReflection

namespace LeapsInBounds.Proofs.StampFoldingFifteen

open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals MapFoldingReflection

private def tests := schedule (rules 1 15) 1 14
private def table := tests.map (·.map packRule)
private def suffixTests := tests.drop 6
private def completions (child : ℕ) := countGaps (table.drop 6) 7 child (16^7)

/-- The gap search has 66 legal normalized prefixes after the seventh stamp. -/
private def prefixes : List ℕ :=
  [19088736, 34817376, 68302176, 101856336, 36783456, 52512096, 72426336, 88154976, 36967776,
   52696416, 21177696, 54662496, 70391136, 103945296, 39195456, 72749616, 88478256, 23405376,
   90444336, 106172976, 36983136, 52711776, 86196576, 54677856, 70406496, 19219296, 34947936,
   101986896, 54862176, 70590816, 39072096, 72556896, 88285536, 36984336, 52712976, 86197776,
   54679056, 70407696, 23282976, 90321936, 106050576, 54863376, 70592016, 39073296, 72558096,
   88286736, 19096896, 34825536, 101864496, 36791616, 52520256, 86074416, 21324576, 54878736,
   70607376, 104092176, 72573456, 88302096, 37114896, 52843536, 72757776, 88486416, 23413536,
   56967696, 90452496, 106181136]

private theorem equal_counts (p : List ℕ) (u v : ℕ) (len : p.length = 7)
    (bounds : p.all (fun x => decide (x < 7)) = true)
    (orig : encode p = u) (mirror : encode (reflect p) = v) : completions v = completions u := by
  have width : p.length + suffixTests.length ≤ 16 := by rw [len]; decide
  have hp (x : ℕ) (hx : x ∈ p) : x < p.length := by
    rw [len]; exact of_decide_eq_true (List.all_eq_true.mp bounds x hx)
  have h := packed_count_reflect suffixTests p width hp
  rw [len,orig,mirror] at h
  exact h

private theorem subtotal_19088736 : completions 19088736 = 9463 := by decide +kernel
private theorem subtotal_106181136 : completions 106181136 = 9463 :=
  (equal_counts [0, 6, 5, 4, 3, 2, 1] 19088736 106181136 rfl (by decide) rfl rfl).trans subtotal_19088736

private theorem subtotal_34817376 : completions 34817376 = 5404 := by decide +kernel
private theorem subtotal_90452496 : completions 90452496 = 5404 :=
  (equal_counts [0, 6, 5, 4, 3, 1, 2] 34817376 90452496 rfl (by decide) rfl rfl).trans subtotal_34817376

private theorem subtotal_68302176 : completions 68302176 = 4640 := by decide +kernel
private theorem subtotal_56967696 : completions 56967696 = 4640 :=
  (equal_counts [0, 6, 5, 3, 2, 1, 4] 68302176 56967696 rfl (by decide) rfl rfl).trans subtotal_68302176

private theorem subtotal_101856336 : completions 101856336 = 4531 := by decide +kernel
private theorem subtotal_23413536 : completions 23413536 = 4531 :=
  (equal_counts [0, 5, 4, 3, 2, 1, 6] 101856336 23413536 rfl (by decide) rfl rfl).trans subtotal_101856336

private theorem subtotal_36783456 : completions 36783456 = 3099 := by decide +kernel
private theorem subtotal_88486416 : completions 88486416 = 3099 :=
  (equal_counts [0, 6, 5, 4, 1, 3, 2] 36783456 88486416 rfl (by decide) rfl rfl).trans subtotal_36783456

private theorem subtotal_52512096 : completions 52512096 = 8716 := by decide +kernel
private theorem subtotal_72757776 : completions 72757776 = 8716 :=
  (equal_counts [0, 6, 5, 4, 1, 2, 3] 52512096 72757776 rfl (by decide) rfl rfl).trans subtotal_52512096

private theorem subtotal_72426336 : completions 72426336 = 4386 := by decide +kernel
private theorem subtotal_52843536 : completions 52843536 = 4386 :=
  (equal_counts [0, 6, 3, 2, 1, 5, 4] 72426336 52843536 rfl (by decide) rfl rfl).trans subtotal_72426336

private theorem subtotal_88154976 : completions 88154976 = 6247 := by decide +kernel
private theorem subtotal_37114896 : completions 37114896 = 6247 :=
  (equal_counts [0, 6, 3, 2, 1, 4, 5] 88154976 37114896 rfl (by decide) rfl rfl).trans subtotal_88154976

private theorem subtotal_36967776 : completions 36967776 = 6304 := by decide +kernel
private theorem subtotal_88302096 : completions 88302096 = 6304 :=
  (equal_counts [0, 6, 5, 1, 4, 3, 2] 36967776 88302096 rfl (by decide) rfl rfl).trans subtotal_36967776

private theorem subtotal_52696416 : completions 52696416 = 2742 := by decide +kernel
private theorem subtotal_72573456 : completions 72573456 = 2742 :=
  (equal_counts [0, 6, 5, 1, 4, 2, 3] 52696416 72573456 rfl (by decide) rfl rfl).trans subtotal_52696416

private theorem subtotal_21177696 : completions 21177696 = 6274 := by decide +kernel
private theorem subtotal_104092176 : completions 104092176 = 6274 :=
  (equal_counts [0, 6, 5, 2, 3, 4, 1] 21177696 104092176 rfl (by decide) rfl rfl).trans subtotal_21177696

private theorem subtotal_54662496 : completions 54662496 = 5326 := by decide +kernel
private theorem subtotal_70607376 : completions 70607376 = 5326 :=
  (equal_counts [0, 6, 5, 1, 2, 4, 3] 54662496 70607376 rfl (by decide) rfl rfl).trans subtotal_54662496

private theorem subtotal_70391136 : completions 70391136 = 7058 := by decide +kernel
private theorem subtotal_54878736 : completions 54878736 = 7058 :=
  (equal_counts [0, 6, 5, 1, 2, 3, 4] 70391136 54878736 rfl (by decide) rfl rfl).trans subtotal_70391136

private theorem subtotal_103945296 : completions 103945296 = 4511 := by decide +kernel
private theorem subtotal_21324576 : completions 21324576 = 4511 :=
  (equal_counts [0, 5, 4, 1, 2, 3, 6] 103945296 21324576 rfl (by decide) rfl rfl).trans subtotal_103945296

private theorem subtotal_39195456 : completions 39195456 = 3296 := by decide +kernel
private theorem subtotal_86074416 : completions 86074416 = 3296 :=
  (equal_counts [0, 4, 3, 1, 6, 5, 2] 39195456 86074416 rfl (by decide) rfl rfl).trans subtotal_39195456

private theorem subtotal_72749616 : completions 72749616 = 6235 := by decide +kernel
private theorem subtotal_52520256 : completions 52520256 = 6235 :=
  (equal_counts [0, 3, 2, 1, 6, 5, 4] 72749616 52520256 rfl (by decide) rfl rfl).trans subtotal_72749616

private theorem subtotal_88478256 : completions 88478256 = 3653 := by decide +kernel
private theorem subtotal_36791616 : completions 36791616 = 3653 :=
  (equal_counts [0, 3, 2, 1, 6, 4, 5] 88478256 36791616 rfl (by decide) rfl rfl).trans subtotal_88478256

private theorem subtotal_23405376 : completions 23405376 = 5105 := by decide +kernel
private theorem subtotal_101864496 : completions 101864496 = 5105 :=
  (equal_counts [0, 4, 3, 2, 5, 6, 1] 23405376 101864496 rfl (by decide) rfl rfl).trans subtotal_23405376

private theorem subtotal_90444336 : completions 90444336 = 3957 := by decide +kernel
private theorem subtotal_34825536 : completions 34825536 = 3957 :=
  (equal_counts [0, 3, 2, 1, 4, 6, 5] 90444336 34825536 rfl (by decide) rfl rfl).trans subtotal_90444336

private theorem subtotal_106172976 : completions 106172976 = 6288 := by decide +kernel
private theorem subtotal_19096896 : completions 19096896 = 6288 :=
  (equal_counts [0, 3, 2, 1, 4, 5, 6] 106172976 19096896 rfl (by decide) rfl rfl).trans subtotal_106172976

private theorem subtotal_36983136 : completions 36983136 = 5501 := by decide +kernel
private theorem subtotal_88286736 : completions 88286736 = 5501 :=
  (equal_counts [0, 6, 1, 5, 4, 3, 2] 36983136 88286736 rfl (by decide) rfl rfl).trans subtotal_36983136

private theorem subtotal_52711776 : completions 52711776 = 3957 := by decide +kernel
private theorem subtotal_72558096 : completions 72558096 = 3957 :=
  (equal_counts [0, 6, 1, 5, 4, 2, 3] 52711776 72558096 rfl (by decide) rfl rfl).trans subtotal_52711776

private theorem subtotal_86196576 : completions 86196576 = 5908 := by decide +kernel
private theorem subtotal_39073296 : completions 39073296 = 5908 :=
  (equal_counts [0, 6, 1, 4, 3, 2, 5] 86196576 39073296 rfl (by decide) rfl rfl).trans subtotal_86196576

private theorem subtotal_54677856 : completions 54677856 = 2578 := by decide +kernel
private theorem subtotal_70592016 : completions 70592016 = 2578 :=
  (equal_counts [0, 6, 1, 5, 2, 4, 3] 54677856 70592016 rfl (by decide) rfl rfl).trans subtotal_54677856

private theorem subtotal_70406496 : completions 70406496 = 5121 := by decide +kernel
private theorem subtotal_54863376 : completions 54863376 = 5121 :=
  (equal_counts [0, 6, 1, 5, 2, 3, 4] 70406496 54863376 rfl (by decide) rfl rfl).trans subtotal_70406496

private theorem subtotal_19219296 : completions 19219296 = 6288 := by decide +kernel
private theorem subtotal_106050576 : completions 106050576 = 6288 :=
  (equal_counts [0, 6, 3, 4, 5, 2, 1] 19219296 106050576 rfl (by decide) rfl rfl).trans subtotal_19219296

private theorem subtotal_34947936 : completions 34947936 = 5501 := by decide +kernel
private theorem subtotal_90321936 : completions 90321936 = 5501 :=
  (equal_counts [0, 6, 3, 4, 5, 1, 2] 34947936 90321936 rfl (by decide) rfl rfl).trans subtotal_34947936

private theorem subtotal_101986896 : completions 101986896 = 3545 := by decide +kernel
private theorem subtotal_23282976 : completions 23282976 = 3545 :=
  (equal_counts [0, 5, 2, 3, 4, 1, 6] 101986896 23282976 rfl (by decide) rfl rfl).trans subtotal_101986896

private theorem subtotal_54862176 : completions 54862176 = 8351 := by decide +kernel
private theorem subtotal_70407696 : completions 70407696 = 8351 :=
  (equal_counts [0, 6, 1, 2, 5, 4, 3] 54862176 70407696 rfl (by decide) rfl rfl).trans subtotal_54862176

private theorem subtotal_70590816 : completions 70590816 = 3063 := by decide +kernel
private theorem subtotal_54679056 : completions 54679056 = 3063 :=
  (equal_counts [0, 6, 1, 2, 5, 3, 4] 70590816 54679056 rfl (by decide) rfl rfl).trans subtotal_70590816

private theorem subtotal_39072096 : completions 39072096 = 3637 := by decide +kernel
private theorem subtotal_86197776 : completions 86197776 = 3637 :=
  (equal_counts [0, 6, 1, 3, 4, 5, 2] 39072096 86197776 rfl (by decide) rfl rfl).trans subtotal_39072096

private theorem subtotal_72556896 : completions 72556896 = 4050 := by decide +kernel
private theorem subtotal_52712976 : completions 52712976 = 4050 :=
  (equal_counts [0, 6, 1, 2, 3, 5, 4] 72556896 52712976 rfl (by decide) rfl rfl).trans subtotal_72556896

private theorem subtotal_88285536 : completions 88285536 = 8688 := by decide +kernel
private theorem subtotal_36984336 : completions 36984336 = 8688 :=
  (equal_counts [0, 6, 1, 2, 3, 4, 5] 88285536 36984336 rfl (by decide) rfl rfl).trans subtotal_88285536

/-- The reflection lemma supplies one subtotal in each of the 33 pairs. -/
private theorem normalized_count : countGaps table 1 0 16 = 346846 := by
  have split := countGaps_split (table.take 6) (table.drop 6) 1 0 16
  rw [List.take_append_drop] at split
  have frontier_eq : frontier (table.take 6) 1 0 16 = prefixes := by decide +kernel
  have length_eq : (table.take 6).length = 6 := by decide +kernel
  rw [split, frontier_eq, length_eq]
  change (prefixes.map completions).sum = 346846
  simp only [prefixes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    subtotal_19088736, subtotal_34817376, subtotal_68302176, subtotal_101856336, subtotal_36783456,
   subtotal_52512096, subtotal_72426336, subtotal_88154976, subtotal_36967776, subtotal_52696416,
   subtotal_21177696, subtotal_54662496, subtotal_70391136, subtotal_103945296, subtotal_39195456,
   subtotal_72749616, subtotal_88478256, subtotal_23405376, subtotal_90444336, subtotal_106172976,
   subtotal_36983136, subtotal_52711776, subtotal_86196576, subtotal_54677856, subtotal_70406496,
   subtotal_19219296, subtotal_34947936, subtotal_101986896, subtotal_54862176, subtotal_70590816,
   subtotal_39072096, subtotal_72556896, subtotal_88285536, subtotal_36984336, subtotal_52712976,
   subtotal_86197776, subtotal_54679056, subtotal_70407696, subtotal_23282976, subtotal_90321936,
   subtotal_106050576, subtotal_54863376, subtotal_70592016, subtotal_39073296, subtotal_72558096,
   subtotal_88286736, subtotal_19096896, subtotal_34825536, subtotal_101864496, subtotal_36791616,
   subtotal_52520256, subtotal_86074416, subtotal_21324576, subtotal_54878736, subtotal_70607376,
   subtotal_104092176, subtotal_72573456, subtotal_88302096, subtotal_37114896, subtotal_52843536,
   subtotal_72757776, subtotal_88486416, subtotal_23413536, subtotal_56967696, subtotal_90452496,
   subtotal_106181136]
  decide

/-- The 346,846 normalized piles give fifteen times that many linear stack orders. -/
public theorem upper_fifteen : StampUpperBound 15 5202690 := by
  exact Nat.le_of_eq (count_from_table 1 15 (by decide) (by decide) table
    346846 5202690 rfl normalized_count (by decide))

end LeapsInBounds.Proofs.StampFoldingFifteen
