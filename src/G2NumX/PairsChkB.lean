/-
G2NumX.PairsChkB (core Lean only, no Mathlib;: the per-interval data checks of the three data
hypotheses: pairsOkB5c (core 5c, both models: dataSizeB and the three pair arrays), pairsOkBS4 (small-J core c, N = 4) and
pairsOkBS3 (small-J N = 3 core): pairsOkArr at J0 - h, J0 + h and J0 (dyadics) on iLo, iHi and iMid. Soundness: G2NumX.PairsB.
-/
import G2NumX.PairsChk
import G2Num.DataSize5c
import G2Num.PilotSmallJ4c
import G2Num.PilotSmallJ3c

namespace G2Num.PairsB

/-- ★ the data check of a core-5c interval (both models) -/
def pairsOkB5c (iv : G2Num.PilotF5c.IvData) : Bool :=
  G2Num.PilotF5c.dataSizeB iv &&
    pairsOkArr iv.model (G2Num.PilotF5c.unpackI iv.iLo) (jLoD iv.j0Num iv.j0Exp iv.hNum iv.hExp) (iv.j0Exp + iv.hExp) &&
    pairsOkArr iv.model (G2Num.PilotF5c.unpackI iv.iHi) (jHiD iv.j0Num iv.j0Exp iv.hNum iv.hExp) (iv.j0Exp + iv.hExp) &&
    pairsOkArr iv.model (G2Num.PilotF5c.unpackI iv.iMid) (iv.j0Num : Int) iv.j0Exp

/-- ★ the data check of a small-J-core-c interval (N = 4) -/
def pairsOkBS4 (iv : G2Num.PilotS4c.IvData) : Bool :=
  pairsOkArr 4 (G2Num.PilotS4c.unpackI iv.iLo) (jLoD iv.j0Num iv.j0Exp iv.hNum iv.hExp) (iv.j0Exp + iv.hExp) &&
    pairsOkArr 4 (G2Num.PilotS4c.unpackI iv.iHi) (jHiD iv.j0Num iv.j0Exp iv.hNum iv.hExp) (iv.j0Exp + iv.hExp) &&
    pairsOkArr 4 (G2Num.PilotS4c.unpackI iv.iMid) (iv.j0Num : Int) iv.j0Exp

/-- ★ the data check of a small-J N = 3 interval -/
def pairsOkBS3 (iv : G2Num.PilotS3c.IvData) : Bool :=
  pairsOkArr 3 (G2Num.PilotS3c.unpackI iv.iLo) (jLoD iv.j0Num iv.j0Exp iv.hNum iv.hExp) (iv.j0Exp + iv.hExp) &&
    pairsOkArr 3 (G2Num.PilotS3c.unpackI iv.iHi) (jHiD iv.j0Num iv.j0Exp iv.hNum iv.hExp) (iv.j0Exp + iv.hExp) &&
    pairsOkArr 3 (G2Num.PilotS3c.unpackI iv.iMid) (iv.j0Num : Int) iv.j0Exp

end G2Num.PairsB
