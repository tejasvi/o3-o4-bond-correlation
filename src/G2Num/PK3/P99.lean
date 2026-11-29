/- G2Num.PK3.P99 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT99, entry 99 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv99

namespace G2Num.PK3

open G2Num.PairsB

theorem p99 :
    (pairsOkArr G2Num.PilotF5c.ivT99.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT99.iLo) (jLoD G2Num.PilotF5c.ivT99.j0Num G2Num.PilotF5c.ivT99.j0Exp G2Num.PilotF5c.ivT99.hNum G2Num.PilotF5c.ivT99.hExp) (G2Num.PilotF5c.ivT99.j0Exp + G2Num.PilotF5c.ivT99.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT99.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT99.iHi) (jHiD G2Num.PilotF5c.ivT99.j0Num G2Num.PilotF5c.ivT99.j0Exp G2Num.PilotF5c.ivT99.hNum G2Num.PilotF5c.ivT99.hExp) (G2Num.PilotF5c.ivT99.j0Exp + G2Num.PilotF5c.ivT99.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT99.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT99.iMid) (G2Num.PilotF5c.ivT99.j0Num : Int) G2Num.PilotF5c.ivT99.j0Exp) = true := by decide +kernel

#print axioms p99

end G2Num.PK3
