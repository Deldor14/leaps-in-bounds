module

public import LeapsInBounds.Proofs.AffineSimple.Triples

@[expose] public section

namespace LeapsInBounds.Proofs.AffineGeneralFive

abbrev G := AffineLineSweep.Graphs 5
abbrev Signs := AffineSimple.Signs 5
export AffineSimple (value X clause offset general_graph offset_ne clauses_iff)

end LeapsInBounds.Proofs.AffineGeneralFive
