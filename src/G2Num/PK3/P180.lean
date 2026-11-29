/- G2Num.PK3.P180 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT180, entry 180 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv180

namespace G2Num.PK3

open G2Num.PairsB

theorem p180 :
    (pairsOkArr G2Num.PilotF5c.ivT180.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT180.iLo) (jLoD G2Num.PilotF5c.ivT180.j0Num G2Num.PilotF5c.ivT180.j0Exp G2Num.PilotF5c.ivT180.hNum G2Num.PilotF5c.ivT180.hExp) (G2Num.PilotF5c.ivT180.j0Exp + G2Num.PilotF5c.ivT180.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT180.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT180.iHi) (jHiD G2Num.PilotF5c.ivT180.j0Num G2Num.PilotF5c.ivT180.j0Exp G2Num.PilotF5c.ivT180.hNum G2Num.PilotF5c.ivT180.hExp) (G2Num.PilotF5c.ivT180.j0Exp + G2Num.PilotF5c.ivT180.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT180.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT180.iMid) (G2Num.PilotF5c.ivT180.j0Num : Int) G2Num.PilotF5c.ivT180.j0Exp) = true := by decide +kernel

#print axioms p180

end G2Num.PK3
