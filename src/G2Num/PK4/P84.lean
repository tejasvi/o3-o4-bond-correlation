/- G2Num.PK4.P84 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv84, entry 84 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv84

namespace G2Num.PK4

open G2Num.PairsB

theorem p84 :
    (pairsOkArr G2Num.PilotF5c.iv84.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv84.iLo) (jLoD G2Num.PilotF5c.iv84.j0Num G2Num.PilotF5c.iv84.j0Exp G2Num.PilotF5c.iv84.hNum G2Num.PilotF5c.iv84.hExp) (G2Num.PilotF5c.iv84.j0Exp + G2Num.PilotF5c.iv84.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv84.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv84.iHi) (jHiD G2Num.PilotF5c.iv84.j0Num G2Num.PilotF5c.iv84.j0Exp G2Num.PilotF5c.iv84.hNum G2Num.PilotF5c.iv84.hExp) (G2Num.PilotF5c.iv84.j0Exp + G2Num.PilotF5c.iv84.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv84.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv84.iMid) (G2Num.PilotF5c.iv84.j0Num : Int) G2Num.PilotF5c.iv84.j0Exp) = true := by decide +kernel

#print axioms p84

end G2Num.PK4
