/- G2Num.PK4.P10 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv10, entry 10 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv10

namespace G2Num.PK4

open G2Num.PairsB

theorem p10 :
    (pairsOkArr G2Num.PilotF5c.iv10.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv10.iLo) (jLoD G2Num.PilotF5c.iv10.j0Num G2Num.PilotF5c.iv10.j0Exp G2Num.PilotF5c.iv10.hNum G2Num.PilotF5c.iv10.hExp) (G2Num.PilotF5c.iv10.j0Exp + G2Num.PilotF5c.iv10.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv10.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv10.iHi) (jHiD G2Num.PilotF5c.iv10.j0Num G2Num.PilotF5c.iv10.j0Exp G2Num.PilotF5c.iv10.hNum G2Num.PilotF5c.iv10.hExp) (G2Num.PilotF5c.iv10.j0Exp + G2Num.PilotF5c.iv10.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv10.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv10.iMid) (G2Num.PilotF5c.iv10.j0Num : Int) G2Num.PilotF5c.iv10.j0Exp) = true := by decide +kernel

#print axioms p10

end G2Num.PK4
