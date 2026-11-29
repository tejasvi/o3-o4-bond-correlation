/- G2Num.PK4.P170 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv170, entry 170 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv170

namespace G2Num.PK4

open G2Num.PairsB

theorem p170 :
    (pairsOkArr G2Num.PilotF5c.iv170.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv170.iLo) (jLoD G2Num.PilotF5c.iv170.j0Num G2Num.PilotF5c.iv170.j0Exp G2Num.PilotF5c.iv170.hNum G2Num.PilotF5c.iv170.hExp) (G2Num.PilotF5c.iv170.j0Exp + G2Num.PilotF5c.iv170.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv170.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv170.iHi) (jHiD G2Num.PilotF5c.iv170.j0Num G2Num.PilotF5c.iv170.j0Exp G2Num.PilotF5c.iv170.hNum G2Num.PilotF5c.iv170.hExp) (G2Num.PilotF5c.iv170.j0Exp + G2Num.PilotF5c.iv170.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv170.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv170.iMid) (G2Num.PilotF5c.iv170.j0Num : Int) G2Num.PilotF5c.iv170.j0Exp) = true := by decide +kernel

#print axioms p170

end G2Num.PK4
