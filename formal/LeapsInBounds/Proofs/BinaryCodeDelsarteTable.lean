module

public import LeapsInBounds.Proofs.BinaryCode
public import LeapsInBounds.Proofs.BinaryCodeDelsarteModFour

/-! Historical binary-code bounds from the tables of Best et al. and of Agrell,
Vardy and Zeger. Each proof starts from the checked bound in the registry
and rules out one or two cardinalities using the parity inequalities. -/

namespace LeapsInBounds.Proofs.BinaryCodeDelsarteTable

open BinaryCode BinaryCodeDelsarteOdd BinaryCodeDelsarteModFour

public theorem upper_19_6 : UpperBound 19 6 1288 := by
  exact @upper_of_odd_rounding 18 3 1288 216 [0, 135, 75, 40, 16, 6, 0, 0, 0, 1]
    binary_code_19_6_upper_1289 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_19_8 : UpperBound 19 8 144 := by
  exact @upper_of_odd_rounding 18 4 144 37 [0, 29, 11, 3]
    binary_code_19_8_upper_145 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_20_6 : UpperBound 20 6 2372 := by
  exact @upper_of_odd_rounding 19 3 2372 5292 [0, 4380, 1890, 1460, 420, 292, 0, 0, 0, 0, 21]
    binary_code_20_6_upper_2373 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_25_10 : UpperBound 25 10 549 := by
  have odd_bound : UpperBound 25 10 550 :=
    @upper_of_odd_rounding 24 5 550 65 [0, 53, 19, 7, 1]
      binary_code_25_10_upper_551 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact @upper_of_mod_four 24 5 549 130 [0, 53, 19, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 19, 53]
    odd_bound (by decide) (by decide) (by decide) (by decide)

public theorem upper_26_10 : UpperBound 26 10 1029 := by
  have odd_bound : UpperBound 26 10 1030 :=
    @upper_of_parity_with_tail 25 5 1030 18640 53760 [0, 12310, 5488, 1970, 512, 65]
      binary_code_26_10_upper_1031 (by decide) (by decide) (by decide)
  exact @upper_of_parity_with_tail 25 5 1029 37280 107520 [0, 12310, 5488, 1970, 512, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65, 512, 1970, 5488, 12310]
    odd_bound (by decide) (by decide) (by decide)

public theorem upper_27_10 : UpperBound 27 10 1764 := by
  exact @upper_of_odd_rounding 26 5 1764 609 [0, 401, 189, 77, 21, 5]
    binary_code_27_10_upper_1765 (by decide) (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.BinaryCodeDelsarteTable
