module

public import LeapsInBounds.Proofs.BinaryCodePlotkinOdd

/-! Exact upper bounds from the odd-cardinality Plotkin inequality. The matching
binary codes are already certified in the registry. -/

namespace LeapsInBounds.Proofs.BinaryCodePlotkinInstances

open BinaryCodePlotkinOdd

public theorem upper_6_4 : BinaryCode.UpperBound 6 4 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_12_8 : BinaryCode.UpperBound 12 8 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_15_10 : BinaryCode.UpperBound 15 10 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_16_10 : BinaryCode.UpperBound 16 10 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_17_10 : BinaryCode.UpperBound 17 10 6 :=
  upper_of_odd_cut (k := 3) (by decide) (by decide)

public theorem upper_18_10 : BinaryCode.UpperBound 18 10 10 :=
  upper_of_odd_cut (k := 5) (by decide) (by decide)

public theorem upper_18_12 : BinaryCode.UpperBound 18 12 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_19_12 : BinaryCode.UpperBound 19 12 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_20_12 : BinaryCode.UpperBound 20 12 6 :=
  upper_of_odd_cut (k := 3) (by decide) (by decide)

public theorem upper_21_12 : BinaryCode.UpperBound 21 12 8 :=
  upper_of_odd_cut (k := 4) (by decide) (by decide)

public theorem upper_21_14 : BinaryCode.UpperBound 21 14 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_22_14 : BinaryCode.UpperBound 22 14 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_24_14 : BinaryCode.UpperBound 24 14 6 :=
  upper_of_odd_cut (k := 3) (by decide) (by decide)

public theorem upper_24_16 : BinaryCode.UpperBound 24 16 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_25_16 : BinaryCode.UpperBound 25 16 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_26_16 : BinaryCode.UpperBound 26 16 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_27_16 : BinaryCode.UpperBound 27 16 6 :=
  upper_of_odd_cut (k := 3) (by decide) (by decide)

public theorem upper_28_16 : BinaryCode.UpperBound 28 16 8 :=
  upper_of_odd_cut (k := 4) (by decide) (by decide)

end LeapsInBounds.Proofs.BinaryCodePlotkinInstances
