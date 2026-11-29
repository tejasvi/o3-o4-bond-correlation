/- G2Num.PK4.P45 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv45, entry 45 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv45

namespace G2Num.PK4

open G2Num.PairsB

theorem p45 :
    (pairsOkArr G2Num.PilotF5c.iv45.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv45.iLo) (jLoD G2Num.PilotF5c.iv45.j0Num G2Num.PilotF5c.iv45.j0Exp G2Num.PilotF5c.iv45.hNum G2Num.PilotF5c.iv45.hExp) (G2Num.PilotF5c.iv45.j0Exp + G2Num.PilotF5c.iv45.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv45.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv45.iHi) (jHiD G2Num.PilotF5c.iv45.j0Num G2Num.PilotF5c.iv45.j0Exp G2Num.PilotF5c.iv45.hNum G2Num.PilotF5c.iv45.hExp) (G2Num.PilotF5c.iv45.j0Exp + G2Num.PilotF5c.iv45.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv45.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv45.iMid) (G2Num.PilotF5c.iv45.j0Num : Int) G2Num.PilotF5c.iv45.j0Exp) = true := by decide +kernel

#print axioms p45

end G2Num.PK4
