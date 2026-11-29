/- G2Num.PK4.P56 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv56, entry 56 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv56

namespace G2Num.PK4

open G2Num.PairsB

theorem p56 :
    (pairsOkArr G2Num.PilotF5c.iv56.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv56.iLo) (jLoD G2Num.PilotF5c.iv56.j0Num G2Num.PilotF5c.iv56.j0Exp G2Num.PilotF5c.iv56.hNum G2Num.PilotF5c.iv56.hExp) (G2Num.PilotF5c.iv56.j0Exp + G2Num.PilotF5c.iv56.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv56.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv56.iHi) (jHiD G2Num.PilotF5c.iv56.j0Num G2Num.PilotF5c.iv56.j0Exp G2Num.PilotF5c.iv56.hNum G2Num.PilotF5c.iv56.hExp) (G2Num.PilotF5c.iv56.j0Exp + G2Num.PilotF5c.iv56.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv56.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv56.iMid) (G2Num.PilotF5c.iv56.j0Num : Int) G2Num.PilotF5c.iv56.j0Exp) = true := by decide +kernel

#print axioms p56

end G2Num.PK4
