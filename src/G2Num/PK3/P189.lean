/- G2Num.PK3.P189 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT189, entry 189 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv189

namespace G2Num.PK3

open G2Num.PairsB

theorem p189 :
    (pairsOkArr G2Num.PilotF5c.ivT189.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT189.iLo) (jLoD G2Num.PilotF5c.ivT189.j0Num G2Num.PilotF5c.ivT189.j0Exp G2Num.PilotF5c.ivT189.hNum G2Num.PilotF5c.ivT189.hExp) (G2Num.PilotF5c.ivT189.j0Exp + G2Num.PilotF5c.ivT189.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT189.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT189.iHi) (jHiD G2Num.PilotF5c.ivT189.j0Num G2Num.PilotF5c.ivT189.j0Exp G2Num.PilotF5c.ivT189.hNum G2Num.PilotF5c.ivT189.hExp) (G2Num.PilotF5c.ivT189.j0Exp + G2Num.PilotF5c.ivT189.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT189.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT189.iMid) (G2Num.PilotF5c.ivT189.j0Num : Int) G2Num.PilotF5c.ivT189.j0Exp) = true := by decide +kernel

#print axioms p189

end G2Num.PK3
