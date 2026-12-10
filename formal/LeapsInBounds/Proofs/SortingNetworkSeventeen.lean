module

public import LeapsInBounds.Proofs.SortingNetworkVanVoorhis

namespace LeapsInBounds.Proofs.SortingNetworkSeventeen

/-- Adding the seventeenth wire costs at least five more comparators. -/
public theorem lower_17 : SortingNetwork.SizeLowerBound 17 56 :=
  SortingNetworkVanVoorhis.step 16 50 SortingNetworkVanVoorhis.lower_16

end LeapsInBounds.Proofs.SortingNetworkSeventeen
