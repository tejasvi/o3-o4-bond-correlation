/- G2Num.PK4.P172 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv172, entry 172 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv172

namespace G2Num.PK4

open G2Num.PairsB

theorem p172 :
    (pairsOkArr G2Num.PilotF5c.iv172.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv172.iLo) (jLoD G2Num.PilotF5c.iv172.j0Num G2Num.PilotF5c.iv172.j0Exp G2Num.PilotF5c.iv172.hNum G2Num.PilotF5c.iv172.hExp) (G2Num.PilotF5c.iv172.j0Exp + G2Num.PilotF5c.iv172.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv172.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv172.iHi) (jHiD G2Num.PilotF5c.iv172.j0Num G2Num.PilotF5c.iv172.j0Exp G2Num.PilotF5c.iv172.hNum G2Num.PilotF5c.iv172.hExp) (G2Num.PilotF5c.iv172.j0Exp + G2Num.PilotF5c.iv172.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv172.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv172.iMid) (G2Num.PilotF5c.iv172.j0Num : Int) G2Num.PilotF5c.iv172.j0Exp) = true := by decide +kernel

#print axioms p172

end G2Num.PK4
