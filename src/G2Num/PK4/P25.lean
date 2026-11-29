/- G2Num.PK4.P25 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv25, entry 25 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv25

namespace G2Num.PK4

open G2Num.PairsB

theorem p25 :
    (pairsOkArr G2Num.PilotF5c.iv25.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv25.iLo) (jLoD G2Num.PilotF5c.iv25.j0Num G2Num.PilotF5c.iv25.j0Exp G2Num.PilotF5c.iv25.hNum G2Num.PilotF5c.iv25.hExp) (G2Num.PilotF5c.iv25.j0Exp + G2Num.PilotF5c.iv25.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv25.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv25.iHi) (jHiD G2Num.PilotF5c.iv25.j0Num G2Num.PilotF5c.iv25.j0Exp G2Num.PilotF5c.iv25.hNum G2Num.PilotF5c.iv25.hExp) (G2Num.PilotF5c.iv25.j0Exp + G2Num.PilotF5c.iv25.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv25.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv25.iMid) (G2Num.PilotF5c.iv25.j0Num : Int) G2Num.PilotF5c.iv25.j0Exp) = true := by decide +kernel

#print axioms p25

end G2Num.PK4
