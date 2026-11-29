/- G2Num.PK3.P137 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT137, entry 137 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv137

namespace G2Num.PK3

open G2Num.PairsB

theorem p137 :
    (pairsOkArr G2Num.PilotF5c.ivT137.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT137.iLo) (jLoD G2Num.PilotF5c.ivT137.j0Num G2Num.PilotF5c.ivT137.j0Exp G2Num.PilotF5c.ivT137.hNum G2Num.PilotF5c.ivT137.hExp) (G2Num.PilotF5c.ivT137.j0Exp + G2Num.PilotF5c.ivT137.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT137.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT137.iHi) (jHiD G2Num.PilotF5c.ivT137.j0Num G2Num.PilotF5c.ivT137.j0Exp G2Num.PilotF5c.ivT137.hNum G2Num.PilotF5c.ivT137.hExp) (G2Num.PilotF5c.ivT137.j0Exp + G2Num.PilotF5c.ivT137.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT137.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT137.iMid) (G2Num.PilotF5c.ivT137.j0Num : Int) G2Num.PilotF5c.ivT137.j0Exp) = true := by decide +kernel

#print axioms p137

end G2Num.PK3
