/- G2Num.PK3.P188 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT188, entry 188 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv188

namespace G2Num.PK3

open G2Num.PairsB

theorem p188 :
    (pairsOkArr G2Num.PilotF5c.ivT188.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT188.iLo) (jLoD G2Num.PilotF5c.ivT188.j0Num G2Num.PilotF5c.ivT188.j0Exp G2Num.PilotF5c.ivT188.hNum G2Num.PilotF5c.ivT188.hExp) (G2Num.PilotF5c.ivT188.j0Exp + G2Num.PilotF5c.ivT188.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT188.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT188.iHi) (jHiD G2Num.PilotF5c.ivT188.j0Num G2Num.PilotF5c.ivT188.j0Exp G2Num.PilotF5c.ivT188.hNum G2Num.PilotF5c.ivT188.hExp) (G2Num.PilotF5c.ivT188.j0Exp + G2Num.PilotF5c.ivT188.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT188.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT188.iMid) (G2Num.PilotF5c.ivT188.j0Num : Int) G2Num.PilotF5c.ivT188.j0Exp) = true := by decide +kernel

#print axioms p188

end G2Num.PK3
