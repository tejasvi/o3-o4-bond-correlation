/- G2Num.PK3.P23 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT23, entry 23 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv23

namespace G2Num.PK3

open G2Num.PairsB

theorem p23 :
    (pairsOkArr G2Num.PilotF5c.ivT23.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT23.iLo) (jLoD G2Num.PilotF5c.ivT23.j0Num G2Num.PilotF5c.ivT23.j0Exp G2Num.PilotF5c.ivT23.hNum G2Num.PilotF5c.ivT23.hExp) (G2Num.PilotF5c.ivT23.j0Exp + G2Num.PilotF5c.ivT23.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT23.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT23.iHi) (jHiD G2Num.PilotF5c.ivT23.j0Num G2Num.PilotF5c.ivT23.j0Exp G2Num.PilotF5c.ivT23.hNum G2Num.PilotF5c.ivT23.hExp) (G2Num.PilotF5c.ivT23.j0Exp + G2Num.PilotF5c.ivT23.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT23.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT23.iMid) (G2Num.PilotF5c.ivT23.j0Num : Int) G2Num.PilotF5c.ivT23.j0Exp) = true := by decide +kernel

#print axioms p23

end G2Num.PK3
