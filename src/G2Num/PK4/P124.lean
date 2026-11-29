/- G2Num.PK4.P124 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv124, entry 124 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv124

namespace G2Num.PK4

open G2Num.PairsB

theorem p124 :
    (pairsOkArr G2Num.PilotF5c.iv124.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv124.iLo) (jLoD G2Num.PilotF5c.iv124.j0Num G2Num.PilotF5c.iv124.j0Exp G2Num.PilotF5c.iv124.hNum G2Num.PilotF5c.iv124.hExp) (G2Num.PilotF5c.iv124.j0Exp + G2Num.PilotF5c.iv124.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv124.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv124.iHi) (jHiD G2Num.PilotF5c.iv124.j0Num G2Num.PilotF5c.iv124.j0Exp G2Num.PilotF5c.iv124.hNum G2Num.PilotF5c.iv124.hExp) (G2Num.PilotF5c.iv124.j0Exp + G2Num.PilotF5c.iv124.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv124.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv124.iMid) (G2Num.PilotF5c.iv124.j0Num : Int) G2Num.PilotF5c.iv124.j0Exp) = true := by decide +kernel

#print axioms p124

end G2Num.PK4
