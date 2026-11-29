/- G2Num.PK3.P187 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT187, entry 187 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv187

namespace G2Num.PK3

open G2Num.PairsB

theorem p187 :
    (pairsOkArr G2Num.PilotF5c.ivT187.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT187.iLo) (jLoD G2Num.PilotF5c.ivT187.j0Num G2Num.PilotF5c.ivT187.j0Exp G2Num.PilotF5c.ivT187.hNum G2Num.PilotF5c.ivT187.hExp) (G2Num.PilotF5c.ivT187.j0Exp + G2Num.PilotF5c.ivT187.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT187.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT187.iHi) (jHiD G2Num.PilotF5c.ivT187.j0Num G2Num.PilotF5c.ivT187.j0Exp G2Num.PilotF5c.ivT187.hNum G2Num.PilotF5c.ivT187.hExp) (G2Num.PilotF5c.ivT187.j0Exp + G2Num.PilotF5c.ivT187.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT187.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT187.iMid) (G2Num.PilotF5c.ivT187.j0Num : Int) G2Num.PilotF5c.ivT187.j0Exp) = true := by decide +kernel

#print axioms p187

end G2Num.PK3
