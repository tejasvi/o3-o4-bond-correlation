/- G2Num.PK3.P66 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT66, entry 66 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv66

namespace G2Num.PK3

open G2Num.PairsB

theorem p66 :
    (pairsOkArr G2Num.PilotF5c.ivT66.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT66.iLo) (jLoD G2Num.PilotF5c.ivT66.j0Num G2Num.PilotF5c.ivT66.j0Exp G2Num.PilotF5c.ivT66.hNum G2Num.PilotF5c.ivT66.hExp) (G2Num.PilotF5c.ivT66.j0Exp + G2Num.PilotF5c.ivT66.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT66.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT66.iHi) (jHiD G2Num.PilotF5c.ivT66.j0Num G2Num.PilotF5c.ivT66.j0Exp G2Num.PilotF5c.ivT66.hNum G2Num.PilotF5c.ivT66.hExp) (G2Num.PilotF5c.ivT66.j0Exp + G2Num.PilotF5c.ivT66.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT66.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT66.iMid) (G2Num.PilotF5c.ivT66.j0Num : Int) G2Num.PilotF5c.ivT66.j0Exp) = true := by decide +kernel

#print axioms p66

end G2Num.PK3
