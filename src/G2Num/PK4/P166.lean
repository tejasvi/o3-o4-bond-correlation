/- G2Num.PK4.P166 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv166, entry 166 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv166

namespace G2Num.PK4

open G2Num.PairsB

theorem p166 :
    (pairsOkArr G2Num.PilotF5c.iv166.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv166.iLo) (jLoD G2Num.PilotF5c.iv166.j0Num G2Num.PilotF5c.iv166.j0Exp G2Num.PilotF5c.iv166.hNum G2Num.PilotF5c.iv166.hExp) (G2Num.PilotF5c.iv166.j0Exp + G2Num.PilotF5c.iv166.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv166.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv166.iHi) (jHiD G2Num.PilotF5c.iv166.j0Num G2Num.PilotF5c.iv166.j0Exp G2Num.PilotF5c.iv166.hNum G2Num.PilotF5c.iv166.hExp) (G2Num.PilotF5c.iv166.j0Exp + G2Num.PilotF5c.iv166.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv166.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv166.iMid) (G2Num.PilotF5c.iv166.j0Num : Int) G2Num.PilotF5c.iv166.j0Exp) = true := by decide +kernel

#print axioms p166

end G2Num.PK4
