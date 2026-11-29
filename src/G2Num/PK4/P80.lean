/- G2Num.PK4.P80 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv80, entry 80 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv80

namespace G2Num.PK4

open G2Num.PairsB

theorem p80 :
    (pairsOkArr G2Num.PilotF5c.iv80.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv80.iLo) (jLoD G2Num.PilotF5c.iv80.j0Num G2Num.PilotF5c.iv80.j0Exp G2Num.PilotF5c.iv80.hNum G2Num.PilotF5c.iv80.hExp) (G2Num.PilotF5c.iv80.j0Exp + G2Num.PilotF5c.iv80.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv80.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv80.iHi) (jHiD G2Num.PilotF5c.iv80.j0Num G2Num.PilotF5c.iv80.j0Exp G2Num.PilotF5c.iv80.hNum G2Num.PilotF5c.iv80.hExp) (G2Num.PilotF5c.iv80.j0Exp + G2Num.PilotF5c.iv80.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv80.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv80.iMid) (G2Num.PilotF5c.iv80.j0Num : Int) G2Num.PilotF5c.iv80.j0Exp) = true := by decide +kernel

#print axioms p80

end G2Num.PK4
