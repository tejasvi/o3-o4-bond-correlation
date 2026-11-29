/- G2Num.PK3.P151 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT151, entry 151 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv151

namespace G2Num.PK3

open G2Num.PairsB

theorem p151 :
    (pairsOkArr G2Num.PilotF5c.ivT151.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT151.iLo) (jLoD G2Num.PilotF5c.ivT151.j0Num G2Num.PilotF5c.ivT151.j0Exp G2Num.PilotF5c.ivT151.hNum G2Num.PilotF5c.ivT151.hExp) (G2Num.PilotF5c.ivT151.j0Exp + G2Num.PilotF5c.ivT151.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT151.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT151.iHi) (jHiD G2Num.PilotF5c.ivT151.j0Num G2Num.PilotF5c.ivT151.j0Exp G2Num.PilotF5c.ivT151.hNum G2Num.PilotF5c.ivT151.hExp) (G2Num.PilotF5c.ivT151.j0Exp + G2Num.PilotF5c.ivT151.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT151.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT151.iMid) (G2Num.PilotF5c.ivT151.j0Num : Int) G2Num.PilotF5c.ivT151.j0Exp) = true := by decide +kernel

#print axioms p151

end G2Num.PK3
