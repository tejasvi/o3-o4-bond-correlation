/- G2Num.PK4.P87 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv87, entry 87 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv87

namespace G2Num.PK4

open G2Num.PairsB

theorem p87 :
    (pairsOkArr G2Num.PilotF5c.iv87.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv87.iLo) (jLoD G2Num.PilotF5c.iv87.j0Num G2Num.PilotF5c.iv87.j0Exp G2Num.PilotF5c.iv87.hNum G2Num.PilotF5c.iv87.hExp) (G2Num.PilotF5c.iv87.j0Exp + G2Num.PilotF5c.iv87.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv87.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv87.iHi) (jHiD G2Num.PilotF5c.iv87.j0Num G2Num.PilotF5c.iv87.j0Exp G2Num.PilotF5c.iv87.hNum G2Num.PilotF5c.iv87.hExp) (G2Num.PilotF5c.iv87.j0Exp + G2Num.PilotF5c.iv87.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv87.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv87.iMid) (G2Num.PilotF5c.iv87.j0Num : Int) G2Num.PilotF5c.iv87.j0Exp) = true := by decide +kernel

#print axioms p87

end G2Num.PK4
