/- G2Num.PK4.P62 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv62, entry 62 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv62

namespace G2Num.PK4

open G2Num.PairsB

theorem p62 :
    (pairsOkArr G2Num.PilotF5c.iv62.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv62.iLo) (jLoD G2Num.PilotF5c.iv62.j0Num G2Num.PilotF5c.iv62.j0Exp G2Num.PilotF5c.iv62.hNum G2Num.PilotF5c.iv62.hExp) (G2Num.PilotF5c.iv62.j0Exp + G2Num.PilotF5c.iv62.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv62.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv62.iHi) (jHiD G2Num.PilotF5c.iv62.j0Num G2Num.PilotF5c.iv62.j0Exp G2Num.PilotF5c.iv62.hNum G2Num.PilotF5c.iv62.hExp) (G2Num.PilotF5c.iv62.j0Exp + G2Num.PilotF5c.iv62.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv62.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv62.iMid) (G2Num.PilotF5c.iv62.j0Num : Int) G2Num.PilotF5c.iv62.j0Exp) = true := by decide +kernel

#print axioms p62

end G2Num.PK4
