/- G2Num.PK3.P102 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT102, entry 102 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv102

namespace G2Num.PK3

open G2Num.PairsB

theorem p102 :
    (pairsOkArr G2Num.PilotF5c.ivT102.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT102.iLo) (jLoD G2Num.PilotF5c.ivT102.j0Num G2Num.PilotF5c.ivT102.j0Exp G2Num.PilotF5c.ivT102.hNum G2Num.PilotF5c.ivT102.hExp) (G2Num.PilotF5c.ivT102.j0Exp + G2Num.PilotF5c.ivT102.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT102.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT102.iHi) (jHiD G2Num.PilotF5c.ivT102.j0Num G2Num.PilotF5c.ivT102.j0Exp G2Num.PilotF5c.ivT102.hNum G2Num.PilotF5c.ivT102.hExp) (G2Num.PilotF5c.ivT102.j0Exp + G2Num.PilotF5c.ivT102.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT102.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT102.iMid) (G2Num.PilotF5c.ivT102.j0Num : Int) G2Num.PilotF5c.ivT102.j0Exp) = true := by decide +kernel

#print axioms p102

end G2Num.PK3
