/- G2Num.PK3.P134 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT134, entry 134 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv134

namespace G2Num.PK3

open G2Num.PairsB

theorem p134 :
    (pairsOkArr G2Num.PilotF5c.ivT134.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT134.iLo) (jLoD G2Num.PilotF5c.ivT134.j0Num G2Num.PilotF5c.ivT134.j0Exp G2Num.PilotF5c.ivT134.hNum G2Num.PilotF5c.ivT134.hExp) (G2Num.PilotF5c.ivT134.j0Exp + G2Num.PilotF5c.ivT134.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT134.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT134.iHi) (jHiD G2Num.PilotF5c.ivT134.j0Num G2Num.PilotF5c.ivT134.j0Exp G2Num.PilotF5c.ivT134.hNum G2Num.PilotF5c.ivT134.hExp) (G2Num.PilotF5c.ivT134.j0Exp + G2Num.PilotF5c.ivT134.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT134.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT134.iMid) (G2Num.PilotF5c.ivT134.j0Num : Int) G2Num.PilotF5c.ivT134.j0Exp) = true := by decide +kernel

#print axioms p134

end G2Num.PK3
