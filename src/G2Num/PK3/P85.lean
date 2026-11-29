/- G2Num.PK3.P85 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT85, entry 85 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv85

namespace G2Num.PK3

open G2Num.PairsB

theorem p85 :
    (pairsOkArr G2Num.PilotF5c.ivT85.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT85.iLo) (jLoD G2Num.PilotF5c.ivT85.j0Num G2Num.PilotF5c.ivT85.j0Exp G2Num.PilotF5c.ivT85.hNum G2Num.PilotF5c.ivT85.hExp) (G2Num.PilotF5c.ivT85.j0Exp + G2Num.PilotF5c.ivT85.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT85.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT85.iHi) (jHiD G2Num.PilotF5c.ivT85.j0Num G2Num.PilotF5c.ivT85.j0Exp G2Num.PilotF5c.ivT85.hNum G2Num.PilotF5c.ivT85.hExp) (G2Num.PilotF5c.ivT85.j0Exp + G2Num.PilotF5c.ivT85.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT85.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT85.iMid) (G2Num.PilotF5c.ivT85.j0Num : Int) G2Num.PilotF5c.ivT85.j0Exp) = true := by decide +kernel

#print axioms p85

end G2Num.PK3
