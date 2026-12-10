module

public import LeapsInBounds.Proofs.BookRamsey31128.Defs
public import LeapsInBounds.Proofs.BookRamsey31128.F000
public import LeapsInBounds.Proofs.BookRamsey31128.F001

public section

namespace LeapsInBounds.Proofs.BookRamsey31128
open LeapsInBounds.Proofs.BookRamseyGen

theorem r124 : GoodE vals 34603008 0 :=
  ok _ (gc r137 (gc r300 (gc r429 (gc r524 (gc r740 (gc r914 (gc r1030 (gn)))))))) 9 _ _ ["...jiI.jiI.jiI.jiI.jiI.jiI.jiI.jiI.dwpW.", "dwpW....lO.lO.hqgI.hqgI..lO.lO.hqgI.hqgI", "..lO.hvW.hqgI..lO.lO.gfOMCbWDKMBCBLMBCBM", "MBCB.hvW.dkM.lO.lO.lO.lO.lO.lO.lO.lO.lO.", "lO.lO.lO.lO.lO.lO.lO.lO.lO.hvW.hvW.hvW.h", "vW.hvW.hvW.hvW.hvW.hvW.hvW.hvW.hvW.byA.b", "yA..............hvW.hvW."] (by decide +kernel)

theorem r1 : GoodE vals 32 0 :=
  ok _ (gc r7 (gc r124 (gc r1128 (gn)))) 13 _ _ [".hnlJ.....hnhL.hvW.hvW.hvW.hvW.hvW.hvW.h", "vW.hvW.hvW.hvW.hvW.hvW.hvW.hvW.jiI.jiI..", "..........hvW.hvW.hnlH...dkM.dkM.dkM.dkM", ".dkM.jiI.jiI.lO.lO.lO.lO.lO.lO.lO.lO.lO.", "lO.lO.lO.lO.lO.lO.lO.lO.lO.hnlH.dwtSgcAd", "wtRgcBfyD.hnhM.jiI.jiI.jiI.jiI.jiI.jiI.j", "iI......................hnlJ..jiI.byA.by", "A.jiI.jiI.jiI.jiI................hnlJ..b", "yA.jiI.."] (by decide +kernel)

/-- $R(B_{3}, B_{11}) \le 28$. -/
theorem upper : LeapsInBounds.BookRamsey.UpperBound 3 11 28 :=
  upper_of_goodEW vals fs ps M hw (ok _ (gc r1 (gn)) 14 _ _
    [".....byA.byA..jiI.jiI.....jiI.jiI.jiI...", "........"] (by decide +kernel))

end LeapsInBounds.Proofs.BookRamsey31128
