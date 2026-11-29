/- G2Num.PK3.P7 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT7, entry 7 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv7

namespace G2Num.PK3

open G2Num.PairsB

theorem p7 :
    (pairsOkArr G2Num.PilotF5c.ivT7.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT7.iLo) (jLoD G2Num.PilotF5c.ivT7.j0Num G2Num.PilotF5c.ivT7.j0Exp G2Num.PilotF5c.ivT7.hNum G2Num.PilotF5c.ivT7.hExp) (G2Num.PilotF5c.ivT7.j0Exp + G2Num.PilotF5c.ivT7.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT7.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT7.iHi) (jHiD G2Num.PilotF5c.ivT7.j0Num G2Num.PilotF5c.ivT7.j0Exp G2Num.PilotF5c.ivT7.hNum G2Num.PilotF5c.ivT7.hExp) (G2Num.PilotF5c.ivT7.j0Exp + G2Num.PilotF5c.ivT7.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT7.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT7.iMid) (G2Num.PilotF5c.ivT7.j0Num : Int) G2Num.PilotF5c.ivT7.j0Exp) = true := by decide +kernel

#print axioms p7

end G2Num.PK3
