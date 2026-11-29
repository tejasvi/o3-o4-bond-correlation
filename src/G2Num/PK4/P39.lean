/- G2Num.PK4.P39 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv39, entry 39 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv39

namespace G2Num.PK4

open G2Num.PairsB

theorem p39 :
    (pairsOkArr G2Num.PilotF5c.iv39.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv39.iLo) (jLoD G2Num.PilotF5c.iv39.j0Num G2Num.PilotF5c.iv39.j0Exp G2Num.PilotF5c.iv39.hNum G2Num.PilotF5c.iv39.hExp) (G2Num.PilotF5c.iv39.j0Exp + G2Num.PilotF5c.iv39.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv39.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv39.iHi) (jHiD G2Num.PilotF5c.iv39.j0Num G2Num.PilotF5c.iv39.j0Exp G2Num.PilotF5c.iv39.hNum G2Num.PilotF5c.iv39.hExp) (G2Num.PilotF5c.iv39.j0Exp + G2Num.PilotF5c.iv39.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv39.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv39.iMid) (G2Num.PilotF5c.iv39.j0Num : Int) G2Num.PilotF5c.iv39.j0Exp) = true := by decide +kernel

#print axioms p39

end G2Num.PK4
