/- G2Num.PK4.P37 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv37, entry 37 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv37

namespace G2Num.PK4

open G2Num.PairsB

theorem p37 :
    (pairsOkArr G2Num.PilotF5c.iv37.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv37.iLo) (jLoD G2Num.PilotF5c.iv37.j0Num G2Num.PilotF5c.iv37.j0Exp G2Num.PilotF5c.iv37.hNum G2Num.PilotF5c.iv37.hExp) (G2Num.PilotF5c.iv37.j0Exp + G2Num.PilotF5c.iv37.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv37.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv37.iHi) (jHiD G2Num.PilotF5c.iv37.j0Num G2Num.PilotF5c.iv37.j0Exp G2Num.PilotF5c.iv37.hNum G2Num.PilotF5c.iv37.hExp) (G2Num.PilotF5c.iv37.j0Exp + G2Num.PilotF5c.iv37.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv37.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv37.iMid) (G2Num.PilotF5c.iv37.j0Num : Int) G2Num.PilotF5c.iv37.j0Exp) = true := by decide +kernel

#print axioms p37

end G2Num.PK4
