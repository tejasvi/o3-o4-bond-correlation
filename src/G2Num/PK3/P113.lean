/- G2Num.PK3.P113 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT113, entry 113 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv113

namespace G2Num.PK3

open G2Num.PairsB

theorem p113 :
    (pairsOkArr G2Num.PilotF5c.ivT113.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT113.iLo) (jLoD G2Num.PilotF5c.ivT113.j0Num G2Num.PilotF5c.ivT113.j0Exp G2Num.PilotF5c.ivT113.hNum G2Num.PilotF5c.ivT113.hExp) (G2Num.PilotF5c.ivT113.j0Exp + G2Num.PilotF5c.ivT113.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT113.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT113.iHi) (jHiD G2Num.PilotF5c.ivT113.j0Num G2Num.PilotF5c.ivT113.j0Exp G2Num.PilotF5c.ivT113.hNum G2Num.PilotF5c.ivT113.hExp) (G2Num.PilotF5c.ivT113.j0Exp + G2Num.PilotF5c.ivT113.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT113.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT113.iMid) (G2Num.PilotF5c.ivT113.j0Num : Int) G2Num.PilotF5c.ivT113.j0Exp) = true := by decide +kernel

#print axioms p113

end G2Num.PK3
