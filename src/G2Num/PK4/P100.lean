/- G2Num.PK4.P100 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv100, entry 100 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv100

namespace G2Num.PK4

open G2Num.PairsB

theorem p100 :
    (pairsOkArr G2Num.PilotF5c.iv100.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv100.iLo) (jLoD G2Num.PilotF5c.iv100.j0Num G2Num.PilotF5c.iv100.j0Exp G2Num.PilotF5c.iv100.hNum G2Num.PilotF5c.iv100.hExp) (G2Num.PilotF5c.iv100.j0Exp + G2Num.PilotF5c.iv100.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv100.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv100.iHi) (jHiD G2Num.PilotF5c.iv100.j0Num G2Num.PilotF5c.iv100.j0Exp G2Num.PilotF5c.iv100.hNum G2Num.PilotF5c.iv100.hExp) (G2Num.PilotF5c.iv100.j0Exp + G2Num.PilotF5c.iv100.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv100.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv100.iMid) (G2Num.PilotF5c.iv100.j0Num : Int) G2Num.PilotF5c.iv100.j0Exp) = true := by decide +kernel

#print axioms p100

end G2Num.PK4
