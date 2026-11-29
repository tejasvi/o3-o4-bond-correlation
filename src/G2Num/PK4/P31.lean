/- G2Num.PK4.P31 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv31, entry 31 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv31

namespace G2Num.PK4

open G2Num.PairsB

theorem p31 :
    (pairsOkArr G2Num.PilotF5c.iv31.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv31.iLo) (jLoD G2Num.PilotF5c.iv31.j0Num G2Num.PilotF5c.iv31.j0Exp G2Num.PilotF5c.iv31.hNum G2Num.PilotF5c.iv31.hExp) (G2Num.PilotF5c.iv31.j0Exp + G2Num.PilotF5c.iv31.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv31.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv31.iHi) (jHiD G2Num.PilotF5c.iv31.j0Num G2Num.PilotF5c.iv31.j0Exp G2Num.PilotF5c.iv31.hNum G2Num.PilotF5c.iv31.hExp) (G2Num.PilotF5c.iv31.j0Exp + G2Num.PilotF5c.iv31.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv31.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv31.iMid) (G2Num.PilotF5c.iv31.j0Num : Int) G2Num.PilotF5c.iv31.j0Exp) = true := by decide +kernel

#print axioms p31

end G2Num.PK4
