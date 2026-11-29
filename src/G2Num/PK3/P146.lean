/- G2Num.PK3.P146 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT146, entry 146 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv146

namespace G2Num.PK3

open G2Num.PairsB

theorem p146 :
    (pairsOkArr G2Num.PilotF5c.ivT146.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT146.iLo) (jLoD G2Num.PilotF5c.ivT146.j0Num G2Num.PilotF5c.ivT146.j0Exp G2Num.PilotF5c.ivT146.hNum G2Num.PilotF5c.ivT146.hExp) (G2Num.PilotF5c.ivT146.j0Exp + G2Num.PilotF5c.ivT146.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT146.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT146.iHi) (jHiD G2Num.PilotF5c.ivT146.j0Num G2Num.PilotF5c.ivT146.j0Exp G2Num.PilotF5c.ivT146.hNum G2Num.PilotF5c.ivT146.hExp) (G2Num.PilotF5c.ivT146.j0Exp + G2Num.PilotF5c.ivT146.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT146.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT146.iMid) (G2Num.PilotF5c.ivT146.j0Num : Int) G2Num.PilotF5c.ivT146.j0Exp) = true := by decide +kernel

#print axioms p146

end G2Num.PK3
