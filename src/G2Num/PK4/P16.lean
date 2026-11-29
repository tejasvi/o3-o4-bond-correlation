/- G2Num.PK4.P16 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv16, entry 16 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv16

namespace G2Num.PK4

open G2Num.PairsB

theorem p16 :
    (pairsOkArr G2Num.PilotF5c.iv16.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv16.iLo) (jLoD G2Num.PilotF5c.iv16.j0Num G2Num.PilotF5c.iv16.j0Exp G2Num.PilotF5c.iv16.hNum G2Num.PilotF5c.iv16.hExp) (G2Num.PilotF5c.iv16.j0Exp + G2Num.PilotF5c.iv16.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv16.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv16.iHi) (jHiD G2Num.PilotF5c.iv16.j0Num G2Num.PilotF5c.iv16.j0Exp G2Num.PilotF5c.iv16.hNum G2Num.PilotF5c.iv16.hExp) (G2Num.PilotF5c.iv16.j0Exp + G2Num.PilotF5c.iv16.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv16.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv16.iMid) (G2Num.PilotF5c.iv16.j0Num : Int) G2Num.PilotF5c.iv16.j0Exp) = true := by decide +kernel

#print axioms p16

end G2Num.PK4
