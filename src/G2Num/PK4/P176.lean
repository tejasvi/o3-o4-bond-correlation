/- G2Num.PK4.P176 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv176, entry 176 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv176

namespace G2Num.PK4

open G2Num.PairsB

theorem p176 :
    (pairsOkArr G2Num.PilotF5c.iv176.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv176.iLo) (jLoD G2Num.PilotF5c.iv176.j0Num G2Num.PilotF5c.iv176.j0Exp G2Num.PilotF5c.iv176.hNum G2Num.PilotF5c.iv176.hExp) (G2Num.PilotF5c.iv176.j0Exp + G2Num.PilotF5c.iv176.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv176.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv176.iHi) (jHiD G2Num.PilotF5c.iv176.j0Num G2Num.PilotF5c.iv176.j0Exp G2Num.PilotF5c.iv176.hNum G2Num.PilotF5c.iv176.hExp) (G2Num.PilotF5c.iv176.j0Exp + G2Num.PilotF5c.iv176.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv176.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv176.iMid) (G2Num.PilotF5c.iv176.j0Num : Int) G2Num.PilotF5c.iv176.j0Exp) = true := by decide +kernel

#print axioms p176

end G2Num.PK4
