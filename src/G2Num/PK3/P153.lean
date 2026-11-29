/- G2Num.PK3.P153 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT153, entry 153 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv153

namespace G2Num.PK3

open G2Num.PairsB

theorem p153 :
    (pairsOkArr G2Num.PilotF5c.ivT153.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT153.iLo) (jLoD G2Num.PilotF5c.ivT153.j0Num G2Num.PilotF5c.ivT153.j0Exp G2Num.PilotF5c.ivT153.hNum G2Num.PilotF5c.ivT153.hExp) (G2Num.PilotF5c.ivT153.j0Exp + G2Num.PilotF5c.ivT153.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT153.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT153.iHi) (jHiD G2Num.PilotF5c.ivT153.j0Num G2Num.PilotF5c.ivT153.j0Exp G2Num.PilotF5c.ivT153.hNum G2Num.PilotF5c.ivT153.hExp) (G2Num.PilotF5c.ivT153.j0Exp + G2Num.PilotF5c.ivT153.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT153.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT153.iMid) (G2Num.PilotF5c.ivT153.j0Num : Int) G2Num.PilotF5c.ivT153.j0Exp) = true := by decide +kernel

#print axioms p153

end G2Num.PK3
