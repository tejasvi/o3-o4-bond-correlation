/- G2Num.PK4.P156 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv156, entry 156 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv156

namespace G2Num.PK4

open G2Num.PairsB

theorem p156 :
    (pairsOkArr G2Num.PilotF5c.iv156.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv156.iLo) (jLoD G2Num.PilotF5c.iv156.j0Num G2Num.PilotF5c.iv156.j0Exp G2Num.PilotF5c.iv156.hNum G2Num.PilotF5c.iv156.hExp) (G2Num.PilotF5c.iv156.j0Exp + G2Num.PilotF5c.iv156.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv156.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv156.iHi) (jHiD G2Num.PilotF5c.iv156.j0Num G2Num.PilotF5c.iv156.j0Exp G2Num.PilotF5c.iv156.hNum G2Num.PilotF5c.iv156.hExp) (G2Num.PilotF5c.iv156.j0Exp + G2Num.PilotF5c.iv156.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv156.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv156.iMid) (G2Num.PilotF5c.iv156.j0Num : Int) G2Num.PilotF5c.iv156.j0Exp) = true := by decide +kernel

#print axioms p156

end G2Num.PK4
