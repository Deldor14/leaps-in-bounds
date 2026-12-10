module

public import LeapsInBounds.Proofs.BookRamsey31026.Defs

public section

namespace LeapsInBounds.Proofs.BookRamsey31026
open LeapsInBounds.Proofs.BookRamseyGen

/-- $R(B_{3}, B_{10}) \le 26$. -/
theorem upper : LeapsInBounds.BookRamsey.UpperBound 3 10 26 :=
  upper_of_goodEW vals fs ps M hw (ok _ (gn) 14 _ _
    ["hnlJ...hnlI..hnlHhnlG.....gcCgcBhS.fyH.f", "yH.dwpV.dwpV.dwpV.dwpV.dwpV.dwpV.dwpV.dw", "pV.dwpV.hivZ.hivZ.hivZ.hivZ.hivZ.hivZ.hi", "vZ.hnhJ.hnhJ.hotV.lO.lO.lO.lO.lO.dwtRgcC", "fyE.dwtRgcCfyE.dwtRgcCfyE.dwtRgcCfyE.dwt", "RgcCfyE.dwtRgcBgcCbmU.dwtRgcBgcCbmU.dwtR", "fyD.dwtRfyD.dwtRgcBfyD.dwtRgcBgcCfyD.lO.", "lO.lO.lO.lO.lO."] (by decide +kernel))

end LeapsInBounds.Proofs.BookRamsey31026
