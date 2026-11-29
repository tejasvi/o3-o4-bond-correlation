/- G2Num.PK3.P125 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT125, entry 125 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv125

namespace G2Num.PK3

open G2Num.PairsB

theorem p125 :
    (pairsOkArr G2Num.PilotF5c.ivT125.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT125.iLo) (jLoD G2Num.PilotF5c.ivT125.j0Num G2Num.PilotF5c.ivT125.j0Exp G2Num.PilotF5c.ivT125.hNum G2Num.PilotF5c.ivT125.hExp) (G2Num.PilotF5c.ivT125.j0Exp + G2Num.PilotF5c.ivT125.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT125.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT125.iHi) (jHiD G2Num.PilotF5c.ivT125.j0Num G2Num.PilotF5c.ivT125.j0Exp G2Num.PilotF5c.ivT125.hNum G2Num.PilotF5c.ivT125.hExp) (G2Num.PilotF5c.ivT125.j0Exp + G2Num.PilotF5c.ivT125.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT125.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT125.iMid) (G2Num.PilotF5c.ivT125.j0Num : Int) G2Num.PilotF5c.ivT125.j0Exp) = true := by decide +kernel

#print axioms p125

end G2Num.PK3
