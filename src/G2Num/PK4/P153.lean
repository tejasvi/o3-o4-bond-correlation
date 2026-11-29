/- G2Num.PK4.P153 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv153, entry 153 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv153

namespace G2Num.PK4

open G2Num.PairsB

theorem p153 :
    (pairsOkArr G2Num.PilotF5c.iv153.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv153.iLo) (jLoD G2Num.PilotF5c.iv153.j0Num G2Num.PilotF5c.iv153.j0Exp G2Num.PilotF5c.iv153.hNum G2Num.PilotF5c.iv153.hExp) (G2Num.PilotF5c.iv153.j0Exp + G2Num.PilotF5c.iv153.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv153.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv153.iHi) (jHiD G2Num.PilotF5c.iv153.j0Num G2Num.PilotF5c.iv153.j0Exp G2Num.PilotF5c.iv153.hNum G2Num.PilotF5c.iv153.hExp) (G2Num.PilotF5c.iv153.j0Exp + G2Num.PilotF5c.iv153.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv153.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv153.iMid) (G2Num.PilotF5c.iv153.j0Num : Int) G2Num.PilotF5c.iv153.j0Exp) = true := by decide +kernel

#print axioms p153

end G2Num.PK4
