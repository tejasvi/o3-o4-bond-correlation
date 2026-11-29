/- G2Num.PK4.P67 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv67, entry 67 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv67

namespace G2Num.PK4

open G2Num.PairsB

theorem p67 :
    (pairsOkArr G2Num.PilotF5c.iv67.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv67.iLo) (jLoD G2Num.PilotF5c.iv67.j0Num G2Num.PilotF5c.iv67.j0Exp G2Num.PilotF5c.iv67.hNum G2Num.PilotF5c.iv67.hExp) (G2Num.PilotF5c.iv67.j0Exp + G2Num.PilotF5c.iv67.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv67.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv67.iHi) (jHiD G2Num.PilotF5c.iv67.j0Num G2Num.PilotF5c.iv67.j0Exp G2Num.PilotF5c.iv67.hNum G2Num.PilotF5c.iv67.hExp) (G2Num.PilotF5c.iv67.j0Exp + G2Num.PilotF5c.iv67.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv67.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv67.iMid) (G2Num.PilotF5c.iv67.j0Num : Int) G2Num.PilotF5c.iv67.j0Exp) = true := by decide +kernel

#print axioms p67

end G2Num.PK4
