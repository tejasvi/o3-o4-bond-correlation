/- G2Num.PK4.P9 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv9, entry 9 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv9

namespace G2Num.PK4

open G2Num.PairsB

theorem p9 :
    (pairsOkArr G2Num.PilotF5c.iv9.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv9.iLo) (jLoD G2Num.PilotF5c.iv9.j0Num G2Num.PilotF5c.iv9.j0Exp G2Num.PilotF5c.iv9.hNum G2Num.PilotF5c.iv9.hExp) (G2Num.PilotF5c.iv9.j0Exp + G2Num.PilotF5c.iv9.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv9.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv9.iHi) (jHiD G2Num.PilotF5c.iv9.j0Num G2Num.PilotF5c.iv9.j0Exp G2Num.PilotF5c.iv9.hNum G2Num.PilotF5c.iv9.hExp) (G2Num.PilotF5c.iv9.j0Exp + G2Num.PilotF5c.iv9.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv9.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv9.iMid) (G2Num.PilotF5c.iv9.j0Num : Int) G2Num.PilotF5c.iv9.j0Exp) = true := by decide +kernel

#print axioms p9

end G2Num.PK4
