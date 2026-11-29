/- G2Num.PK3.P24 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT24, entry 24 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv24

namespace G2Num.PK3

open G2Num.PairsB

theorem p24 :
    (pairsOkArr G2Num.PilotF5c.ivT24.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT24.iLo) (jLoD G2Num.PilotF5c.ivT24.j0Num G2Num.PilotF5c.ivT24.j0Exp G2Num.PilotF5c.ivT24.hNum G2Num.PilotF5c.ivT24.hExp) (G2Num.PilotF5c.ivT24.j0Exp + G2Num.PilotF5c.ivT24.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT24.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT24.iHi) (jHiD G2Num.PilotF5c.ivT24.j0Num G2Num.PilotF5c.ivT24.j0Exp G2Num.PilotF5c.ivT24.hNum G2Num.PilotF5c.ivT24.hExp) (G2Num.PilotF5c.ivT24.j0Exp + G2Num.PilotF5c.ivT24.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT24.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT24.iMid) (G2Num.PilotF5c.ivT24.j0Num : Int) G2Num.PilotF5c.ivT24.j0Exp) = true := by decide +kernel

#print axioms p24

end G2Num.PK3
