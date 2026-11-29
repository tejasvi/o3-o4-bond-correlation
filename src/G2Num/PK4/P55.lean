/- G2Num.PK4.P55 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv55, entry 55 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv55

namespace G2Num.PK4

open G2Num.PairsB

theorem p55 :
    (pairsOkArr G2Num.PilotF5c.iv55.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv55.iLo) (jLoD G2Num.PilotF5c.iv55.j0Num G2Num.PilotF5c.iv55.j0Exp G2Num.PilotF5c.iv55.hNum G2Num.PilotF5c.iv55.hExp) (G2Num.PilotF5c.iv55.j0Exp + G2Num.PilotF5c.iv55.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv55.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv55.iHi) (jHiD G2Num.PilotF5c.iv55.j0Num G2Num.PilotF5c.iv55.j0Exp G2Num.PilotF5c.iv55.hNum G2Num.PilotF5c.iv55.hExp) (G2Num.PilotF5c.iv55.j0Exp + G2Num.PilotF5c.iv55.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv55.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv55.iMid) (G2Num.PilotF5c.iv55.j0Num : Int) G2Num.PilotF5c.iv55.j0Exp) = true := by decide +kernel

#print axioms p55

end G2Num.PK4
