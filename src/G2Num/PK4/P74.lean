/- G2Num.PK4.P74 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv74, entry 74 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv74

namespace G2Num.PK4

open G2Num.PairsB

theorem p74 :
    (pairsOkArr G2Num.PilotF5c.iv74.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv74.iLo) (jLoD G2Num.PilotF5c.iv74.j0Num G2Num.PilotF5c.iv74.j0Exp G2Num.PilotF5c.iv74.hNum G2Num.PilotF5c.iv74.hExp) (G2Num.PilotF5c.iv74.j0Exp + G2Num.PilotF5c.iv74.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv74.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv74.iHi) (jHiD G2Num.PilotF5c.iv74.j0Num G2Num.PilotF5c.iv74.j0Exp G2Num.PilotF5c.iv74.hNum G2Num.PilotF5c.iv74.hExp) (G2Num.PilotF5c.iv74.j0Exp + G2Num.PilotF5c.iv74.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv74.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv74.iMid) (G2Num.PilotF5c.iv74.j0Num : Int) G2Num.PilotF5c.iv74.j0Exp) = true := by decide +kernel

#print axioms p74

end G2Num.PK4
