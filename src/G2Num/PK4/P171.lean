/- G2Num.PK4.P171 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv171, entry 171 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv171

namespace G2Num.PK4

open G2Num.PairsB

theorem p171 :
    (pairsOkArr G2Num.PilotF5c.iv171.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv171.iLo) (jLoD G2Num.PilotF5c.iv171.j0Num G2Num.PilotF5c.iv171.j0Exp G2Num.PilotF5c.iv171.hNum G2Num.PilotF5c.iv171.hExp) (G2Num.PilotF5c.iv171.j0Exp + G2Num.PilotF5c.iv171.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv171.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv171.iHi) (jHiD G2Num.PilotF5c.iv171.j0Num G2Num.PilotF5c.iv171.j0Exp G2Num.PilotF5c.iv171.hNum G2Num.PilotF5c.iv171.hExp) (G2Num.PilotF5c.iv171.j0Exp + G2Num.PilotF5c.iv171.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv171.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv171.iMid) (G2Num.PilotF5c.iv171.j0Num : Int) G2Num.PilotF5c.iv171.j0Exp) = true := by decide +kernel

#print axioms p171

end G2Num.PK4
