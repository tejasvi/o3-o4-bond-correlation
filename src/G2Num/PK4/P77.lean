/- G2Num.PK4.P77 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv77, entry 77 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv77

namespace G2Num.PK4

open G2Num.PairsB

theorem p77 :
    (pairsOkArr G2Num.PilotF5c.iv77.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv77.iLo) (jLoD G2Num.PilotF5c.iv77.j0Num G2Num.PilotF5c.iv77.j0Exp G2Num.PilotF5c.iv77.hNum G2Num.PilotF5c.iv77.hExp) (G2Num.PilotF5c.iv77.j0Exp + G2Num.PilotF5c.iv77.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv77.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv77.iHi) (jHiD G2Num.PilotF5c.iv77.j0Num G2Num.PilotF5c.iv77.j0Exp G2Num.PilotF5c.iv77.hNum G2Num.PilotF5c.iv77.hExp) (G2Num.PilotF5c.iv77.j0Exp + G2Num.PilotF5c.iv77.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv77.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv77.iMid) (G2Num.PilotF5c.iv77.j0Num : Int) G2Num.PilotF5c.iv77.j0Exp) = true := by decide +kernel

#print axioms p77

end G2Num.PK4
