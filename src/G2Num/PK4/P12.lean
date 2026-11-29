/- G2Num.PK4.P12 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv12, entry 12 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv12

namespace G2Num.PK4

open G2Num.PairsB

theorem p12 :
    (pairsOkArr G2Num.PilotF5c.iv12.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv12.iLo) (jLoD G2Num.PilotF5c.iv12.j0Num G2Num.PilotF5c.iv12.j0Exp G2Num.PilotF5c.iv12.hNum G2Num.PilotF5c.iv12.hExp) (G2Num.PilotF5c.iv12.j0Exp + G2Num.PilotF5c.iv12.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv12.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv12.iHi) (jHiD G2Num.PilotF5c.iv12.j0Num G2Num.PilotF5c.iv12.j0Exp G2Num.PilotF5c.iv12.hNum G2Num.PilotF5c.iv12.hExp) (G2Num.PilotF5c.iv12.j0Exp + G2Num.PilotF5c.iv12.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv12.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv12.iMid) (G2Num.PilotF5c.iv12.j0Num : Int) G2Num.PilotF5c.iv12.j0Exp) = true := by decide +kernel

#print axioms p12

end G2Num.PK4
