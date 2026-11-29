/- G2Num.PK4.P140 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv140, entry 140 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv140

namespace G2Num.PK4

open G2Num.PairsB

theorem p140 :
    (pairsOkArr G2Num.PilotF5c.iv140.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv140.iLo) (jLoD G2Num.PilotF5c.iv140.j0Num G2Num.PilotF5c.iv140.j0Exp G2Num.PilotF5c.iv140.hNum G2Num.PilotF5c.iv140.hExp) (G2Num.PilotF5c.iv140.j0Exp + G2Num.PilotF5c.iv140.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv140.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv140.iHi) (jHiD G2Num.PilotF5c.iv140.j0Num G2Num.PilotF5c.iv140.j0Exp G2Num.PilotF5c.iv140.hNum G2Num.PilotF5c.iv140.hExp) (G2Num.PilotF5c.iv140.j0Exp + G2Num.PilotF5c.iv140.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv140.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv140.iMid) (G2Num.PilotF5c.iv140.j0Num : Int) G2Num.PilotF5c.iv140.j0Exp) = true := by decide +kernel

#print axioms p140

end G2Num.PK4
