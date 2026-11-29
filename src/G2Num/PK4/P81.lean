/- G2Num.PK4.P81 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv81, entry 81 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv81

namespace G2Num.PK4

open G2Num.PairsB

theorem p81 :
    (pairsOkArr G2Num.PilotF5c.iv81.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv81.iLo) (jLoD G2Num.PilotF5c.iv81.j0Num G2Num.PilotF5c.iv81.j0Exp G2Num.PilotF5c.iv81.hNum G2Num.PilotF5c.iv81.hExp) (G2Num.PilotF5c.iv81.j0Exp + G2Num.PilotF5c.iv81.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv81.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv81.iHi) (jHiD G2Num.PilotF5c.iv81.j0Num G2Num.PilotF5c.iv81.j0Exp G2Num.PilotF5c.iv81.hNum G2Num.PilotF5c.iv81.hExp) (G2Num.PilotF5c.iv81.j0Exp + G2Num.PilotF5c.iv81.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv81.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv81.iMid) (G2Num.PilotF5c.iv81.j0Num : Int) G2Num.PilotF5c.iv81.j0Exp) = true := by decide +kernel

#print axioms p81

end G2Num.PK4
