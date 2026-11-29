/- G2Num.PK4.P95 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv95, entry 95 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv95

namespace G2Num.PK4

open G2Num.PairsB

theorem p95 :
    (pairsOkArr G2Num.PilotF5c.iv95.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv95.iLo) (jLoD G2Num.PilotF5c.iv95.j0Num G2Num.PilotF5c.iv95.j0Exp G2Num.PilotF5c.iv95.hNum G2Num.PilotF5c.iv95.hExp) (G2Num.PilotF5c.iv95.j0Exp + G2Num.PilotF5c.iv95.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv95.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv95.iHi) (jHiD G2Num.PilotF5c.iv95.j0Num G2Num.PilotF5c.iv95.j0Exp G2Num.PilotF5c.iv95.hNum G2Num.PilotF5c.iv95.hExp) (G2Num.PilotF5c.iv95.j0Exp + G2Num.PilotF5c.iv95.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv95.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv95.iMid) (G2Num.PilotF5c.iv95.j0Num : Int) G2Num.PilotF5c.iv95.j0Exp) = true := by decide +kernel

#print axioms p95

end G2Num.PK4
