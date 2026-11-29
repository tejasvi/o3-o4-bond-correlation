/- G2Num.PK4.P146 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv146, entry 146 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv146

namespace G2Num.PK4

open G2Num.PairsB

theorem p146 :
    (pairsOkArr G2Num.PilotF5c.iv146.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv146.iLo) (jLoD G2Num.PilotF5c.iv146.j0Num G2Num.PilotF5c.iv146.j0Exp G2Num.PilotF5c.iv146.hNum G2Num.PilotF5c.iv146.hExp) (G2Num.PilotF5c.iv146.j0Exp + G2Num.PilotF5c.iv146.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv146.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv146.iHi) (jHiD G2Num.PilotF5c.iv146.j0Num G2Num.PilotF5c.iv146.j0Exp G2Num.PilotF5c.iv146.hNum G2Num.PilotF5c.iv146.hExp) (G2Num.PilotF5c.iv146.j0Exp + G2Num.PilotF5c.iv146.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv146.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv146.iMid) (G2Num.PilotF5c.iv146.j0Num : Int) G2Num.PilotF5c.iv146.j0Exp) = true := by decide +kernel

#print axioms p146

end G2Num.PK4
