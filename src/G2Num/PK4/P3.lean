/- G2Num.PK4.P3 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv3, entry 3 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv3

namespace G2Num.PK4

open G2Num.PairsB

theorem p3 :
    (pairsOkArr G2Num.PilotF5c.iv3.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv3.iLo) (jLoD G2Num.PilotF5c.iv3.j0Num G2Num.PilotF5c.iv3.j0Exp G2Num.PilotF5c.iv3.hNum G2Num.PilotF5c.iv3.hExp) (G2Num.PilotF5c.iv3.j0Exp + G2Num.PilotF5c.iv3.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv3.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv3.iHi) (jHiD G2Num.PilotF5c.iv3.j0Num G2Num.PilotF5c.iv3.j0Exp G2Num.PilotF5c.iv3.hNum G2Num.PilotF5c.iv3.hExp) (G2Num.PilotF5c.iv3.j0Exp + G2Num.PilotF5c.iv3.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv3.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv3.iMid) (G2Num.PilotF5c.iv3.j0Num : Int) G2Num.PilotF5c.iv3.j0Exp) = true := by decide +kernel

#print axioms p3

end G2Num.PK4
