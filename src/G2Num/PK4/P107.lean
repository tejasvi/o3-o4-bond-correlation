/- G2Num.PK4.P107 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv107, entry 107 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv107

namespace G2Num.PK4

open G2Num.PairsB

theorem p107 :
    (pairsOkArr G2Num.PilotF5c.iv107.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv107.iLo) (jLoD G2Num.PilotF5c.iv107.j0Num G2Num.PilotF5c.iv107.j0Exp G2Num.PilotF5c.iv107.hNum G2Num.PilotF5c.iv107.hExp) (G2Num.PilotF5c.iv107.j0Exp + G2Num.PilotF5c.iv107.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv107.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv107.iHi) (jHiD G2Num.PilotF5c.iv107.j0Num G2Num.PilotF5c.iv107.j0Exp G2Num.PilotF5c.iv107.hNum G2Num.PilotF5c.iv107.hExp) (G2Num.PilotF5c.iv107.j0Exp + G2Num.PilotF5c.iv107.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv107.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv107.iMid) (G2Num.PilotF5c.iv107.j0Num : Int) G2Num.PilotF5c.iv107.j0Exp) = true := by decide +kernel

#print axioms p107

end G2Num.PK4
