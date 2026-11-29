/- G2Num.PK4.P155 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv155, entry 155 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv155

namespace G2Num.PK4

open G2Num.PairsB

theorem p155 :
    (pairsOkArr G2Num.PilotF5c.iv155.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv155.iLo) (jLoD G2Num.PilotF5c.iv155.j0Num G2Num.PilotF5c.iv155.j0Exp G2Num.PilotF5c.iv155.hNum G2Num.PilotF5c.iv155.hExp) (G2Num.PilotF5c.iv155.j0Exp + G2Num.PilotF5c.iv155.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv155.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv155.iHi) (jHiD G2Num.PilotF5c.iv155.j0Num G2Num.PilotF5c.iv155.j0Exp G2Num.PilotF5c.iv155.hNum G2Num.PilotF5c.iv155.hExp) (G2Num.PilotF5c.iv155.j0Exp + G2Num.PilotF5c.iv155.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv155.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv155.iMid) (G2Num.PilotF5c.iv155.j0Num : Int) G2Num.PilotF5c.iv155.j0Exp) = true := by decide +kernel

#print axioms p155

end G2Num.PK4
