/- G2Num.PK4.P4 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv4, entry 4 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv4

namespace G2Num.PK4

open G2Num.PairsB

theorem p4 :
    (pairsOkArr G2Num.PilotF5c.iv4.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv4.iLo) (jLoD G2Num.PilotF5c.iv4.j0Num G2Num.PilotF5c.iv4.j0Exp G2Num.PilotF5c.iv4.hNum G2Num.PilotF5c.iv4.hExp) (G2Num.PilotF5c.iv4.j0Exp + G2Num.PilotF5c.iv4.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv4.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv4.iHi) (jHiD G2Num.PilotF5c.iv4.j0Num G2Num.PilotF5c.iv4.j0Exp G2Num.PilotF5c.iv4.hNum G2Num.PilotF5c.iv4.hExp) (G2Num.PilotF5c.iv4.j0Exp + G2Num.PilotF5c.iv4.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv4.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv4.iMid) (G2Num.PilotF5c.iv4.j0Num : Int) G2Num.PilotF5c.iv4.j0Exp) = true := by decide +kernel

#print axioms p4

end G2Num.PK4
