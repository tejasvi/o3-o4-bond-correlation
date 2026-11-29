/- G2Num.PK3.P11 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT11, entry 11 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv11

namespace G2Num.PK3

open G2Num.PairsB

theorem p11 :
    (pairsOkArr G2Num.PilotF5c.ivT11.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT11.iLo) (jLoD G2Num.PilotF5c.ivT11.j0Num G2Num.PilotF5c.ivT11.j0Exp G2Num.PilotF5c.ivT11.hNum G2Num.PilotF5c.ivT11.hExp) (G2Num.PilotF5c.ivT11.j0Exp + G2Num.PilotF5c.ivT11.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT11.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT11.iHi) (jHiD G2Num.PilotF5c.ivT11.j0Num G2Num.PilotF5c.ivT11.j0Exp G2Num.PilotF5c.ivT11.hNum G2Num.PilotF5c.ivT11.hExp) (G2Num.PilotF5c.ivT11.j0Exp + G2Num.PilotF5c.ivT11.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT11.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT11.iMid) (G2Num.PilotF5c.ivT11.j0Num : Int) G2Num.PilotF5c.ivT11.j0Exp) = true := by decide +kernel

#print axioms p11

end G2Num.PK3
