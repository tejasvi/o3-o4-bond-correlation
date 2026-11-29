/- G2Num.PK4.P59 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv59, entry 59 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv59

namespace G2Num.PK4

open G2Num.PairsB

theorem p59 :
    (pairsOkArr G2Num.PilotF5c.iv59.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv59.iLo) (jLoD G2Num.PilotF5c.iv59.j0Num G2Num.PilotF5c.iv59.j0Exp G2Num.PilotF5c.iv59.hNum G2Num.PilotF5c.iv59.hExp) (G2Num.PilotF5c.iv59.j0Exp + G2Num.PilotF5c.iv59.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv59.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv59.iHi) (jHiD G2Num.PilotF5c.iv59.j0Num G2Num.PilotF5c.iv59.j0Exp G2Num.PilotF5c.iv59.hNum G2Num.PilotF5c.iv59.hExp) (G2Num.PilotF5c.iv59.j0Exp + G2Num.PilotF5c.iv59.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv59.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv59.iMid) (G2Num.PilotF5c.iv59.j0Num : Int) G2Num.PilotF5c.iv59.j0Exp) = true := by decide +kernel

#print axioms p59

end G2Num.PK4
