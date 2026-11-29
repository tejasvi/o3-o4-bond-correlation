/- G2Num.PK4.P18 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv18, entry 18 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv18

namespace G2Num.PK4

open G2Num.PairsB

theorem p18 :
    (pairsOkArr G2Num.PilotF5c.iv18.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv18.iLo) (jLoD G2Num.PilotF5c.iv18.j0Num G2Num.PilotF5c.iv18.j0Exp G2Num.PilotF5c.iv18.hNum G2Num.PilotF5c.iv18.hExp) (G2Num.PilotF5c.iv18.j0Exp + G2Num.PilotF5c.iv18.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv18.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv18.iHi) (jHiD G2Num.PilotF5c.iv18.j0Num G2Num.PilotF5c.iv18.j0Exp G2Num.PilotF5c.iv18.hNum G2Num.PilotF5c.iv18.hExp) (G2Num.PilotF5c.iv18.j0Exp + G2Num.PilotF5c.iv18.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv18.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv18.iMid) (G2Num.PilotF5c.iv18.j0Num : Int) G2Num.PilotF5c.iv18.j0Exp) = true := by decide +kernel

#print axioms p18

end G2Num.PK4
