/- G2Num.PK4.P54 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv54, entry 54 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv54

namespace G2Num.PK4

open G2Num.PairsB

theorem p54 :
    (pairsOkArr G2Num.PilotF5c.iv54.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv54.iLo) (jLoD G2Num.PilotF5c.iv54.j0Num G2Num.PilotF5c.iv54.j0Exp G2Num.PilotF5c.iv54.hNum G2Num.PilotF5c.iv54.hExp) (G2Num.PilotF5c.iv54.j0Exp + G2Num.PilotF5c.iv54.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv54.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv54.iHi) (jHiD G2Num.PilotF5c.iv54.j0Num G2Num.PilotF5c.iv54.j0Exp G2Num.PilotF5c.iv54.hNum G2Num.PilotF5c.iv54.hExp) (G2Num.PilotF5c.iv54.j0Exp + G2Num.PilotF5c.iv54.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv54.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv54.iMid) (G2Num.PilotF5c.iv54.j0Num : Int) G2Num.PilotF5c.iv54.j0Exp) = true := by decide +kernel

#print axioms p54

end G2Num.PK4
