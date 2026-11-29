/- G2Num.PK3.P175 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT175, entry 175 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv175

namespace G2Num.PK3

open G2Num.PairsB

theorem p175 :
    (pairsOkArr G2Num.PilotF5c.ivT175.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT175.iLo) (jLoD G2Num.PilotF5c.ivT175.j0Num G2Num.PilotF5c.ivT175.j0Exp G2Num.PilotF5c.ivT175.hNum G2Num.PilotF5c.ivT175.hExp) (G2Num.PilotF5c.ivT175.j0Exp + G2Num.PilotF5c.ivT175.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT175.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT175.iHi) (jHiD G2Num.PilotF5c.ivT175.j0Num G2Num.PilotF5c.ivT175.j0Exp G2Num.PilotF5c.ivT175.hNum G2Num.PilotF5c.ivT175.hExp) (G2Num.PilotF5c.ivT175.j0Exp + G2Num.PilotF5c.ivT175.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT175.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT175.iMid) (G2Num.PilotF5c.ivT175.j0Num : Int) G2Num.PilotF5c.ivT175.j0Exp) = true := by decide +kernel

#print axioms p175

end G2Num.PK3
