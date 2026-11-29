/- G2Num.PK4.P98 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv98, entry 98 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv98

namespace G2Num.PK4

open G2Num.PairsB

theorem p98 :
    (pairsOkArr G2Num.PilotF5c.iv98.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv98.iLo) (jLoD G2Num.PilotF5c.iv98.j0Num G2Num.PilotF5c.iv98.j0Exp G2Num.PilotF5c.iv98.hNum G2Num.PilotF5c.iv98.hExp) (G2Num.PilotF5c.iv98.j0Exp + G2Num.PilotF5c.iv98.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv98.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv98.iHi) (jHiD G2Num.PilotF5c.iv98.j0Num G2Num.PilotF5c.iv98.j0Exp G2Num.PilotF5c.iv98.hNum G2Num.PilotF5c.iv98.hExp) (G2Num.PilotF5c.iv98.j0Exp + G2Num.PilotF5c.iv98.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv98.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv98.iMid) (G2Num.PilotF5c.iv98.j0Num : Int) G2Num.PilotF5c.iv98.j0Exp) = true := by decide +kernel

#print axioms p98

end G2Num.PK4
