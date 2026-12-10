module

public import LeapsInBounds.Proofs.CircleInSquareEight.Data

/-! # Kernel checks of the vertex distances and central diamond membership -/

@[expose] public section
namespace LeapsInBounds.Proofs.CircleInSquareEight


set_option maxRecDepth 8192
set_option maxHeartbeats 0

def checkRow (r : Region) : Bool :=
  (List.finRange 40).all fun q => adj r q ||
    (regionVerts r).all fun u => (regionVerts q).all (close u)

private theorem close_0 : checkRow 0 = true := by decide +kernel
private theorem close_1 : checkRow 1 = true := by decide +kernel
private theorem close_2 : checkRow 2 = true := by decide +kernel
private theorem close_3 : checkRow 3 = true := by decide +kernel
private theorem close_4 : checkRow 4 = true := by decide +kernel
private theorem close_5 : checkRow 5 = true := by decide +kernel
private theorem close_6 : checkRow 6 = true := by decide +kernel
private theorem close_7 : checkRow 7 = true := by decide +kernel
private theorem close_8 : checkRow 8 = true := by decide +kernel
private theorem close_9 : checkRow 9 = true := by decide +kernel
private theorem close_10 : checkRow 10 = true := by decide +kernel
private theorem close_11 : checkRow 11 = true := by decide +kernel
private theorem close_12 : checkRow 12 = true := by decide +kernel
private theorem close_13 : checkRow 13 = true := by decide +kernel
private theorem close_14 : checkRow 14 = true := by decide +kernel
private theorem close_15 : checkRow 15 = true := by decide +kernel
private theorem close_16 : checkRow 16 = true := by decide +kernel
private theorem close_17 : checkRow 17 = true := by decide +kernel
private theorem close_18 : checkRow 18 = true := by decide +kernel
private theorem close_19 : checkRow 19 = true := by decide +kernel
private theorem close_20 : checkRow 20 = true := by decide +kernel
private theorem close_21 : checkRow 21 = true := by decide +kernel
private theorem close_22 : checkRow 22 = true := by decide +kernel
private theorem close_23 : checkRow 23 = true := by decide +kernel
private theorem close_24 : checkRow 24 = true := by decide +kernel
private theorem close_25 : checkRow 25 = true := by decide +kernel
private theorem close_26 : checkRow 26 = true := by decide +kernel
private theorem close_27 : checkRow 27 = true := by decide +kernel
private theorem close_28 : checkRow 28 = true := by decide +kernel
private theorem close_29 : checkRow 29 = true := by decide +kernel
private theorem close_30 : checkRow 30 = true := by decide +kernel
private theorem close_31 : checkRow 31 = true := by decide +kernel
private theorem close_32 : checkRow 32 = true := by decide +kernel
private theorem close_33 : checkRow 33 = true := by decide +kernel
private theorem close_34 : checkRow 34 = true := by decide +kernel
private theorem close_35 : checkRow 35 = true := by decide +kernel
private theorem close_36 : checkRow 36 = true := by decide +kernel
private theorem close_37 : checkRow 37 = true := by decide +kernel
private theorem close_38 : checkRow 38 = true := by decide +kernel
private theorem close_39 : checkRow 39 = true := by decide +kernel

private theorem allRows (r : Region) : checkRow r = true := by
  fin_cases r
  · exact close_0
  · exact close_1
  · exact close_2
  · exact close_3
  · exact close_4
  · exact close_5
  · exact close_6
  · exact close_7
  · exact close_8
  · exact close_9
  · exact close_10
  · exact close_11
  · exact close_12
  · exact close_13
  · exact close_14
  · exact close_15
  · exact close_16
  · exact close_17
  · exact close_18
  · exact close_19
  · exact close_20
  · exact close_21
  · exact close_22
  · exact close_23
  · exact close_24
  · exact close_25
  · exact close_26
  · exact close_27
  · exact close_28
  · exact close_29
  · exact close_30
  · exact close_31
  · exact close_32
  · exact close_33
  · exact close_34
  · exact close_35
  · exact close_36
  · exact close_37
  · exact close_38
  · exact close_39

theorem pair_close {r q : Region} {p z : Point} (h : adj r q = false)
    (hp : Hull (regionVerts r) p) (hz : Hull (regionVerts q) z) : sqDist p z ≤ bound.val := by
  apply hull_close hp hz
  have hh := List.all_eq_true.mp (allRows r) q (List.mem_finRange _)
  simp only [h, Bool.false_or] at hh
  intro u hu v hv
  exact List.all_eq_true.mp (List.all_eq_true.mp hh u hu) v hv

private theorem markedVertices : (List.finRange 40).all (fun r =>
    !inner r || (regionVerts r).all inMiddle) = true := by decide +kernel

theorem marked_middle {r : Region} {p : Point} (hm : inner r = true)
    (hp : Hull (regionVerts r) p) : middle p := by
  apply hp _ mix_middle
  have h := List.all_eq_true.mp markedVertices r (List.mem_finRange _)
  simp only [hm, Bool.not_true, Bool.false_or] at h
  exact fun v hv => middle_sound (List.all_eq_true.mp h v hv)

theorem same_group : ∀ r q : Region, group r = group q → adj r q = false := by decide +kernel

end LeapsInBounds.Proofs.CircleInSquareEight
