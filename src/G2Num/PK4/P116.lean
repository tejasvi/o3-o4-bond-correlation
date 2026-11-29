/- G2Num.PK4.P116 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv116, entry 116 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv116

namespace G2Num.PK4

open G2Num.PairsB

theorem p116 :
    (pairsOkArr G2Num.PilotF5c.iv116.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv116.iLo) (jLoD G2Num.PilotF5c.iv116.j0Num G2Num.PilotF5c.iv116.j0Exp G2Num.PilotF5c.iv116.hNum G2Num.PilotF5c.iv116.hExp) (G2Num.PilotF5c.iv116.j0Exp + G2Num.PilotF5c.iv116.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv116.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv116.iHi) (jHiD G2Num.PilotF5c.iv116.j0Num G2Num.PilotF5c.iv116.j0Exp G2Num.PilotF5c.iv116.hNum G2Num.PilotF5c.iv116.hExp) (G2Num.PilotF5c.iv116.j0Exp + G2Num.PilotF5c.iv116.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv116.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv116.iMid) (G2Num.PilotF5c.iv116.j0Num : Int) G2Num.PilotF5c.iv116.j0Exp) = true := by decide +kernel

#print axioms p116

end G2Num.PK4
