/- G2Num.PK3.P143 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT143, entry 143 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv143

namespace G2Num.PK3

open G2Num.PairsB

theorem p143 :
    (pairsOkArr G2Num.PilotF5c.ivT143.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT143.iLo) (jLoD G2Num.PilotF5c.ivT143.j0Num G2Num.PilotF5c.ivT143.j0Exp G2Num.PilotF5c.ivT143.hNum G2Num.PilotF5c.ivT143.hExp) (G2Num.PilotF5c.ivT143.j0Exp + G2Num.PilotF5c.ivT143.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT143.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT143.iHi) (jHiD G2Num.PilotF5c.ivT143.j0Num G2Num.PilotF5c.ivT143.j0Exp G2Num.PilotF5c.ivT143.hNum G2Num.PilotF5c.ivT143.hExp) (G2Num.PilotF5c.ivT143.j0Exp + G2Num.PilotF5c.ivT143.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT143.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT143.iMid) (G2Num.PilotF5c.ivT143.j0Num : Int) G2Num.PilotF5c.ivT143.j0Exp) = true := by decide +kernel

#print axioms p143

end G2Num.PK3
