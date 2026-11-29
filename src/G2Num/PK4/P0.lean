/- G2Num.PK4.P0 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv0, entry 0 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv0

namespace G2Num.PK4

open G2Num.PairsB

theorem p0 :
    (pairsOkArr G2Num.PilotF5c.iv0.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv0.iLo) (jLoD G2Num.PilotF5c.iv0.j0Num G2Num.PilotF5c.iv0.j0Exp G2Num.PilotF5c.iv0.hNum G2Num.PilotF5c.iv0.hExp) (G2Num.PilotF5c.iv0.j0Exp + G2Num.PilotF5c.iv0.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv0.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv0.iHi) (jHiD G2Num.PilotF5c.iv0.j0Num G2Num.PilotF5c.iv0.j0Exp G2Num.PilotF5c.iv0.hNum G2Num.PilotF5c.iv0.hExp) (G2Num.PilotF5c.iv0.j0Exp + G2Num.PilotF5c.iv0.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv0.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv0.iMid) (G2Num.PilotF5c.iv0.j0Num : Int) G2Num.PilotF5c.iv0.j0Exp) = true := by decide +kernel

#print axioms p0

end G2Num.PK4
