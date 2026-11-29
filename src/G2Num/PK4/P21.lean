/- G2Num.PK4.P21 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv21, entry 21 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv21

namespace G2Num.PK4

open G2Num.PairsB

theorem p21 :
    (pairsOkArr G2Num.PilotF5c.iv21.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv21.iLo) (jLoD G2Num.PilotF5c.iv21.j0Num G2Num.PilotF5c.iv21.j0Exp G2Num.PilotF5c.iv21.hNum G2Num.PilotF5c.iv21.hExp) (G2Num.PilotF5c.iv21.j0Exp + G2Num.PilotF5c.iv21.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv21.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv21.iHi) (jHiD G2Num.PilotF5c.iv21.j0Num G2Num.PilotF5c.iv21.j0Exp G2Num.PilotF5c.iv21.hNum G2Num.PilotF5c.iv21.hExp) (G2Num.PilotF5c.iv21.j0Exp + G2Num.PilotF5c.iv21.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv21.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv21.iMid) (G2Num.PilotF5c.iv21.j0Num : Int) G2Num.PilotF5c.iv21.j0Exp) = true := by decide +kernel

#print axioms p21

end G2Num.PK4
