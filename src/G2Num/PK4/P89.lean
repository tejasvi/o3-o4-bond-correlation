/- G2Num.PK4.P89 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv89, entry 89 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv89

namespace G2Num.PK4

open G2Num.PairsB

theorem p89 :
    (pairsOkArr G2Num.PilotF5c.iv89.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv89.iLo) (jLoD G2Num.PilotF5c.iv89.j0Num G2Num.PilotF5c.iv89.j0Exp G2Num.PilotF5c.iv89.hNum G2Num.PilotF5c.iv89.hExp) (G2Num.PilotF5c.iv89.j0Exp + G2Num.PilotF5c.iv89.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv89.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv89.iHi) (jHiD G2Num.PilotF5c.iv89.j0Num G2Num.PilotF5c.iv89.j0Exp G2Num.PilotF5c.iv89.hNum G2Num.PilotF5c.iv89.hExp) (G2Num.PilotF5c.iv89.j0Exp + G2Num.PilotF5c.iv89.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv89.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv89.iMid) (G2Num.PilotF5c.iv89.j0Num : Int) G2Num.PilotF5c.iv89.j0Exp) = true := by decide +kernel

#print axioms p89

end G2Num.PK4
