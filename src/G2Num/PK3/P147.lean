/- G2Num.PK3.P147 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT147, entry 147 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv147

namespace G2Num.PK3

open G2Num.PairsB

theorem p147 :
    (pairsOkArr G2Num.PilotF5c.ivT147.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT147.iLo) (jLoD G2Num.PilotF5c.ivT147.j0Num G2Num.PilotF5c.ivT147.j0Exp G2Num.PilotF5c.ivT147.hNum G2Num.PilotF5c.ivT147.hExp) (G2Num.PilotF5c.ivT147.j0Exp + G2Num.PilotF5c.ivT147.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT147.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT147.iHi) (jHiD G2Num.PilotF5c.ivT147.j0Num G2Num.PilotF5c.ivT147.j0Exp G2Num.PilotF5c.ivT147.hNum G2Num.PilotF5c.ivT147.hExp) (G2Num.PilotF5c.ivT147.j0Exp + G2Num.PilotF5c.ivT147.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT147.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT147.iMid) (G2Num.PilotF5c.ivT147.j0Num : Int) G2Num.PilotF5c.ivT147.j0Exp) = true := by decide +kernel

#print axioms p147

end G2Num.PK3
