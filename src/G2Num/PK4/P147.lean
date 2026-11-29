/- G2Num.PK4.P147 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv147, entry 147 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv147

namespace G2Num.PK4

open G2Num.PairsB

theorem p147 :
    (pairsOkArr G2Num.PilotF5c.iv147.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv147.iLo) (jLoD G2Num.PilotF5c.iv147.j0Num G2Num.PilotF5c.iv147.j0Exp G2Num.PilotF5c.iv147.hNum G2Num.PilotF5c.iv147.hExp) (G2Num.PilotF5c.iv147.j0Exp + G2Num.PilotF5c.iv147.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv147.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv147.iHi) (jHiD G2Num.PilotF5c.iv147.j0Num G2Num.PilotF5c.iv147.j0Exp G2Num.PilotF5c.iv147.hNum G2Num.PilotF5c.iv147.hExp) (G2Num.PilotF5c.iv147.j0Exp + G2Num.PilotF5c.iv147.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv147.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv147.iMid) (G2Num.PilotF5c.iv147.j0Num : Int) G2Num.PilotF5c.iv147.j0Exp) = true := by decide +kernel

#print axioms p147

end G2Num.PK4
