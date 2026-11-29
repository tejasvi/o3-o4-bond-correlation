/- G2Num.PK3.P100 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT100, entry 100 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv100

namespace G2Num.PK3

open G2Num.PairsB

theorem p100 :
    (pairsOkArr G2Num.PilotF5c.ivT100.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT100.iLo) (jLoD G2Num.PilotF5c.ivT100.j0Num G2Num.PilotF5c.ivT100.j0Exp G2Num.PilotF5c.ivT100.hNum G2Num.PilotF5c.ivT100.hExp) (G2Num.PilotF5c.ivT100.j0Exp + G2Num.PilotF5c.ivT100.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT100.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT100.iHi) (jHiD G2Num.PilotF5c.ivT100.j0Num G2Num.PilotF5c.ivT100.j0Exp G2Num.PilotF5c.ivT100.hNum G2Num.PilotF5c.ivT100.hExp) (G2Num.PilotF5c.ivT100.j0Exp + G2Num.PilotF5c.ivT100.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT100.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT100.iMid) (G2Num.PilotF5c.ivT100.j0Num : Int) G2Num.PilotF5c.ivT100.j0Exp) = true := by decide +kernel

#print axioms p100

end G2Num.PK3
