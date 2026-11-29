/- G2Num.PK3.P110 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT110, entry 110 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv110

namespace G2Num.PK3

open G2Num.PairsB

theorem p110 :
    (pairsOkArr G2Num.PilotF5c.ivT110.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT110.iLo) (jLoD G2Num.PilotF5c.ivT110.j0Num G2Num.PilotF5c.ivT110.j0Exp G2Num.PilotF5c.ivT110.hNum G2Num.PilotF5c.ivT110.hExp) (G2Num.PilotF5c.ivT110.j0Exp + G2Num.PilotF5c.ivT110.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT110.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT110.iHi) (jHiD G2Num.PilotF5c.ivT110.j0Num G2Num.PilotF5c.ivT110.j0Exp G2Num.PilotF5c.ivT110.hNum G2Num.PilotF5c.ivT110.hExp) (G2Num.PilotF5c.ivT110.j0Exp + G2Num.PilotF5c.ivT110.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT110.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT110.iMid) (G2Num.PilotF5c.ivT110.j0Num : Int) G2Num.PilotF5c.ivT110.j0Exp) = true := by decide +kernel

#print axioms p110

end G2Num.PK3
