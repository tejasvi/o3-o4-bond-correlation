/- G2Num.PK4.P145 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv145, entry 145 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv145

namespace G2Num.PK4

open G2Num.PairsB

theorem p145 :
    (pairsOkArr G2Num.PilotF5c.iv145.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv145.iLo) (jLoD G2Num.PilotF5c.iv145.j0Num G2Num.PilotF5c.iv145.j0Exp G2Num.PilotF5c.iv145.hNum G2Num.PilotF5c.iv145.hExp) (G2Num.PilotF5c.iv145.j0Exp + G2Num.PilotF5c.iv145.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv145.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv145.iHi) (jHiD G2Num.PilotF5c.iv145.j0Num G2Num.PilotF5c.iv145.j0Exp G2Num.PilotF5c.iv145.hNum G2Num.PilotF5c.iv145.hExp) (G2Num.PilotF5c.iv145.j0Exp + G2Num.PilotF5c.iv145.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv145.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv145.iMid) (G2Num.PilotF5c.iv145.j0Num : Int) G2Num.PilotF5c.iv145.j0Exp) = true := by decide +kernel

#print axioms p145

end G2Num.PK4
