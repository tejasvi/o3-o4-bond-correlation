/- G2Num.PK4.P6 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv6, entry 6 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv6

namespace G2Num.PK4

open G2Num.PairsB

theorem p6 :
    (pairsOkArr G2Num.PilotF5c.iv6.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv6.iLo) (jLoD G2Num.PilotF5c.iv6.j0Num G2Num.PilotF5c.iv6.j0Exp G2Num.PilotF5c.iv6.hNum G2Num.PilotF5c.iv6.hExp) (G2Num.PilotF5c.iv6.j0Exp + G2Num.PilotF5c.iv6.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv6.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv6.iHi) (jHiD G2Num.PilotF5c.iv6.j0Num G2Num.PilotF5c.iv6.j0Exp G2Num.PilotF5c.iv6.hNum G2Num.PilotF5c.iv6.hExp) (G2Num.PilotF5c.iv6.j0Exp + G2Num.PilotF5c.iv6.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv6.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv6.iMid) (G2Num.PilotF5c.iv6.j0Num : Int) G2Num.PilotF5c.iv6.j0Exp) = true := by decide +kernel

#print axioms p6

end G2Num.PK4
