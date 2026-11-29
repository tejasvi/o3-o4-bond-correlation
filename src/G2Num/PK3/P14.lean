/- G2Num.PK3.P14 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT14, entry 14 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv14

namespace G2Num.PK3

open G2Num.PairsB

theorem p14 :
    (pairsOkArr G2Num.PilotF5c.ivT14.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT14.iLo) (jLoD G2Num.PilotF5c.ivT14.j0Num G2Num.PilotF5c.ivT14.j0Exp G2Num.PilotF5c.ivT14.hNum G2Num.PilotF5c.ivT14.hExp) (G2Num.PilotF5c.ivT14.j0Exp + G2Num.PilotF5c.ivT14.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT14.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT14.iHi) (jHiD G2Num.PilotF5c.ivT14.j0Num G2Num.PilotF5c.ivT14.j0Exp G2Num.PilotF5c.ivT14.hNum G2Num.PilotF5c.ivT14.hExp) (G2Num.PilotF5c.ivT14.j0Exp + G2Num.PilotF5c.ivT14.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT14.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT14.iMid) (G2Num.PilotF5c.ivT14.j0Num : Int) G2Num.PilotF5c.ivT14.j0Exp) = true := by decide +kernel

#print axioms p14

end G2Num.PK3
