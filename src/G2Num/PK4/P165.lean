/- G2Num.PK4.P165 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv165, entry 165 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv165

namespace G2Num.PK4

open G2Num.PairsB

theorem p165 :
    (pairsOkArr G2Num.PilotF5c.iv165.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv165.iLo) (jLoD G2Num.PilotF5c.iv165.j0Num G2Num.PilotF5c.iv165.j0Exp G2Num.PilotF5c.iv165.hNum G2Num.PilotF5c.iv165.hExp) (G2Num.PilotF5c.iv165.j0Exp + G2Num.PilotF5c.iv165.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv165.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv165.iHi) (jHiD G2Num.PilotF5c.iv165.j0Num G2Num.PilotF5c.iv165.j0Exp G2Num.PilotF5c.iv165.hNum G2Num.PilotF5c.iv165.hExp) (G2Num.PilotF5c.iv165.j0Exp + G2Num.PilotF5c.iv165.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv165.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv165.iMid) (G2Num.PilotF5c.iv165.j0Num : Int) G2Num.PilotF5c.iv165.j0Exp) = true := by decide +kernel

#print axioms p165

end G2Num.PK4
