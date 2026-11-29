/- G2Num.PK4.P82 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv82, entry 82 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv82

namespace G2Num.PK4

open G2Num.PairsB

theorem p82 :
    (pairsOkArr G2Num.PilotF5c.iv82.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv82.iLo) (jLoD G2Num.PilotF5c.iv82.j0Num G2Num.PilotF5c.iv82.j0Exp G2Num.PilotF5c.iv82.hNum G2Num.PilotF5c.iv82.hExp) (G2Num.PilotF5c.iv82.j0Exp + G2Num.PilotF5c.iv82.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv82.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv82.iHi) (jHiD G2Num.PilotF5c.iv82.j0Num G2Num.PilotF5c.iv82.j0Exp G2Num.PilotF5c.iv82.hNum G2Num.PilotF5c.iv82.hExp) (G2Num.PilotF5c.iv82.j0Exp + G2Num.PilotF5c.iv82.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv82.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv82.iMid) (G2Num.PilotF5c.iv82.j0Num : Int) G2Num.PilotF5c.iv82.j0Exp) = true := by decide +kernel

#print axioms p82

end G2Num.PK4
