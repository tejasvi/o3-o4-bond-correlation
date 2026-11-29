/- G2Num.PK4.P85 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv85, entry 85 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv85

namespace G2Num.PK4

open G2Num.PairsB

theorem p85 :
    (pairsOkArr G2Num.PilotF5c.iv85.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv85.iLo) (jLoD G2Num.PilotF5c.iv85.j0Num G2Num.PilotF5c.iv85.j0Exp G2Num.PilotF5c.iv85.hNum G2Num.PilotF5c.iv85.hExp) (G2Num.PilotF5c.iv85.j0Exp + G2Num.PilotF5c.iv85.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv85.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv85.iHi) (jHiD G2Num.PilotF5c.iv85.j0Num G2Num.PilotF5c.iv85.j0Exp G2Num.PilotF5c.iv85.hNum G2Num.PilotF5c.iv85.hExp) (G2Num.PilotF5c.iv85.j0Exp + G2Num.PilotF5c.iv85.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv85.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv85.iMid) (G2Num.PilotF5c.iv85.j0Num : Int) G2Num.PilotF5c.iv85.j0Exp) = true := by decide +kernel

#print axioms p85

end G2Num.PK4
