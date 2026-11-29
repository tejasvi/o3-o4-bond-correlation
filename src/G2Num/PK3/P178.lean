/- G2Num.PK3.P178 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT178, entry 178 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv178

namespace G2Num.PK3

open G2Num.PairsB

theorem p178 :
    (pairsOkArr G2Num.PilotF5c.ivT178.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT178.iLo) (jLoD G2Num.PilotF5c.ivT178.j0Num G2Num.PilotF5c.ivT178.j0Exp G2Num.PilotF5c.ivT178.hNum G2Num.PilotF5c.ivT178.hExp) (G2Num.PilotF5c.ivT178.j0Exp + G2Num.PilotF5c.ivT178.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT178.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT178.iHi) (jHiD G2Num.PilotF5c.ivT178.j0Num G2Num.PilotF5c.ivT178.j0Exp G2Num.PilotF5c.ivT178.hNum G2Num.PilotF5c.ivT178.hExp) (G2Num.PilotF5c.ivT178.j0Exp + G2Num.PilotF5c.ivT178.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT178.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT178.iMid) (G2Num.PilotF5c.ivT178.j0Num : Int) G2Num.PilotF5c.ivT178.j0Exp) = true := by decide +kernel

#print axioms p178

end G2Num.PK3
