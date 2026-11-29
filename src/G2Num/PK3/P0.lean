/- G2Num.PK3.P0 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT0, entry 0 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv0

namespace G2Num.PK3

open G2Num.PairsB

theorem p0 :
    (pairsOkArr G2Num.PilotF5c.ivT0.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT0.iLo) (jLoD G2Num.PilotF5c.ivT0.j0Num G2Num.PilotF5c.ivT0.j0Exp G2Num.PilotF5c.ivT0.hNum G2Num.PilotF5c.ivT0.hExp) (G2Num.PilotF5c.ivT0.j0Exp + G2Num.PilotF5c.ivT0.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT0.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT0.iHi) (jHiD G2Num.PilotF5c.ivT0.j0Num G2Num.PilotF5c.ivT0.j0Exp G2Num.PilotF5c.ivT0.hNum G2Num.PilotF5c.ivT0.hExp) (G2Num.PilotF5c.ivT0.j0Exp + G2Num.PilotF5c.ivT0.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT0.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT0.iMid) (G2Num.PilotF5c.ivT0.j0Num : Int) G2Num.PilotF5c.ivT0.j0Exp) = true := by decide +kernel

#print axioms p0

end G2Num.PK3
