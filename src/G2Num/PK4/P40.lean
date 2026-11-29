/- G2Num.PK4.P40 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv40, entry 40 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv40

namespace G2Num.PK4

open G2Num.PairsB

theorem p40 :
    (pairsOkArr G2Num.PilotF5c.iv40.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv40.iLo) (jLoD G2Num.PilotF5c.iv40.j0Num G2Num.PilotF5c.iv40.j0Exp G2Num.PilotF5c.iv40.hNum G2Num.PilotF5c.iv40.hExp) (G2Num.PilotF5c.iv40.j0Exp + G2Num.PilotF5c.iv40.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv40.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv40.iHi) (jHiD G2Num.PilotF5c.iv40.j0Num G2Num.PilotF5c.iv40.j0Exp G2Num.PilotF5c.iv40.hNum G2Num.PilotF5c.iv40.hExp) (G2Num.PilotF5c.iv40.j0Exp + G2Num.PilotF5c.iv40.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv40.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv40.iMid) (G2Num.PilotF5c.iv40.j0Num : Int) G2Num.PilotF5c.iv40.j0Exp) = true := by decide +kernel

#print axioms p40

end G2Num.PK4
