/- G2Num.PK3.P135 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT135, entry 135 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv135

namespace G2Num.PK3

open G2Num.PairsB

theorem p135 :
    (pairsOkArr G2Num.PilotF5c.ivT135.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT135.iLo) (jLoD G2Num.PilotF5c.ivT135.j0Num G2Num.PilotF5c.ivT135.j0Exp G2Num.PilotF5c.ivT135.hNum G2Num.PilotF5c.ivT135.hExp) (G2Num.PilotF5c.ivT135.j0Exp + G2Num.PilotF5c.ivT135.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT135.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT135.iHi) (jHiD G2Num.PilotF5c.ivT135.j0Num G2Num.PilotF5c.ivT135.j0Exp G2Num.PilotF5c.ivT135.hNum G2Num.PilotF5c.ivT135.hExp) (G2Num.PilotF5c.ivT135.j0Exp + G2Num.PilotF5c.ivT135.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT135.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT135.iMid) (G2Num.PilotF5c.ivT135.j0Num : Int) G2Num.PilotF5c.ivT135.j0Exp) = true := by decide +kernel

#print axioms p135

end G2Num.PK3
