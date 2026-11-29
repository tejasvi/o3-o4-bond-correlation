/- G2Num.PK4.P157 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv157, entry 157 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv157

namespace G2Num.PK4

open G2Num.PairsB

theorem p157 :
    (pairsOkArr G2Num.PilotF5c.iv157.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv157.iLo) (jLoD G2Num.PilotF5c.iv157.j0Num G2Num.PilotF5c.iv157.j0Exp G2Num.PilotF5c.iv157.hNum G2Num.PilotF5c.iv157.hExp) (G2Num.PilotF5c.iv157.j0Exp + G2Num.PilotF5c.iv157.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv157.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv157.iHi) (jHiD G2Num.PilotF5c.iv157.j0Num G2Num.PilotF5c.iv157.j0Exp G2Num.PilotF5c.iv157.hNum G2Num.PilotF5c.iv157.hExp) (G2Num.PilotF5c.iv157.j0Exp + G2Num.PilotF5c.iv157.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv157.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv157.iMid) (G2Num.PilotF5c.iv157.j0Num : Int) G2Num.PilotF5c.iv157.j0Exp) = true := by decide +kernel

#print axioms p157

end G2Num.PK4
