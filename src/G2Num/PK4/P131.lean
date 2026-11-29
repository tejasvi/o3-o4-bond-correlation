/- G2Num.PK4.P131 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv131, entry 131 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv131

namespace G2Num.PK4

open G2Num.PairsB

theorem p131 :
    (pairsOkArr G2Num.PilotF5c.iv131.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv131.iLo) (jLoD G2Num.PilotF5c.iv131.j0Num G2Num.PilotF5c.iv131.j0Exp G2Num.PilotF5c.iv131.hNum G2Num.PilotF5c.iv131.hExp) (G2Num.PilotF5c.iv131.j0Exp + G2Num.PilotF5c.iv131.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv131.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv131.iHi) (jHiD G2Num.PilotF5c.iv131.j0Num G2Num.PilotF5c.iv131.j0Exp G2Num.PilotF5c.iv131.hNum G2Num.PilotF5c.iv131.hExp) (G2Num.PilotF5c.iv131.j0Exp + G2Num.PilotF5c.iv131.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv131.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv131.iMid) (G2Num.PilotF5c.iv131.j0Num : Int) G2Num.PilotF5c.iv131.j0Exp) = true := by decide +kernel

#print axioms p131

end G2Num.PK4
