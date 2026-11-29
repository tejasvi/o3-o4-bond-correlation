/- G2Num.PK4.P61 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv61, entry 61 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv61

namespace G2Num.PK4

open G2Num.PairsB

theorem p61 :
    (pairsOkArr G2Num.PilotF5c.iv61.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv61.iLo) (jLoD G2Num.PilotF5c.iv61.j0Num G2Num.PilotF5c.iv61.j0Exp G2Num.PilotF5c.iv61.hNum G2Num.PilotF5c.iv61.hExp) (G2Num.PilotF5c.iv61.j0Exp + G2Num.PilotF5c.iv61.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv61.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv61.iHi) (jHiD G2Num.PilotF5c.iv61.j0Num G2Num.PilotF5c.iv61.j0Exp G2Num.PilotF5c.iv61.hNum G2Num.PilotF5c.iv61.hExp) (G2Num.PilotF5c.iv61.j0Exp + G2Num.PilotF5c.iv61.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv61.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv61.iMid) (G2Num.PilotF5c.iv61.j0Num : Int) G2Num.PilotF5c.iv61.j0Exp) = true := by decide +kernel

#print axioms p61

end G2Num.PK4
