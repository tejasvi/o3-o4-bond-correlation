/- G2Num.PK3.P109 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT109, entry 109 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv109

namespace G2Num.PK3

open G2Num.PairsB

theorem p109 :
    (pairsOkArr G2Num.PilotF5c.ivT109.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT109.iLo) (jLoD G2Num.PilotF5c.ivT109.j0Num G2Num.PilotF5c.ivT109.j0Exp G2Num.PilotF5c.ivT109.hNum G2Num.PilotF5c.ivT109.hExp) (G2Num.PilotF5c.ivT109.j0Exp + G2Num.PilotF5c.ivT109.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT109.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT109.iHi) (jHiD G2Num.PilotF5c.ivT109.j0Num G2Num.PilotF5c.ivT109.j0Exp G2Num.PilotF5c.ivT109.hNum G2Num.PilotF5c.ivT109.hExp) (G2Num.PilotF5c.ivT109.j0Exp + G2Num.PilotF5c.ivT109.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT109.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT109.iMid) (G2Num.PilotF5c.ivT109.j0Num : Int) G2Num.PilotF5c.ivT109.j0Exp) = true := by decide +kernel

#print axioms p109

end G2Num.PK3
