/- G2Num.PK3.P156 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT156, entry 156 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv156

namespace G2Num.PK3

open G2Num.PairsB

theorem p156 :
    (pairsOkArr G2Num.PilotF5c.ivT156.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT156.iLo) (jLoD G2Num.PilotF5c.ivT156.j0Num G2Num.PilotF5c.ivT156.j0Exp G2Num.PilotF5c.ivT156.hNum G2Num.PilotF5c.ivT156.hExp) (G2Num.PilotF5c.ivT156.j0Exp + G2Num.PilotF5c.ivT156.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT156.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT156.iHi) (jHiD G2Num.PilotF5c.ivT156.j0Num G2Num.PilotF5c.ivT156.j0Exp G2Num.PilotF5c.ivT156.hNum G2Num.PilotF5c.ivT156.hExp) (G2Num.PilotF5c.ivT156.j0Exp + G2Num.PilotF5c.ivT156.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT156.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT156.iMid) (G2Num.PilotF5c.ivT156.j0Num : Int) G2Num.PilotF5c.ivT156.j0Exp) = true := by decide +kernel

#print axioms p156

end G2Num.PK3
