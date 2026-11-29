/- G2Num.PK4.P148 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv148, entry 148 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv148

namespace G2Num.PK4

open G2Num.PairsB

theorem p148 :
    (pairsOkArr G2Num.PilotF5c.iv148.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv148.iLo) (jLoD G2Num.PilotF5c.iv148.j0Num G2Num.PilotF5c.iv148.j0Exp G2Num.PilotF5c.iv148.hNum G2Num.PilotF5c.iv148.hExp) (G2Num.PilotF5c.iv148.j0Exp + G2Num.PilotF5c.iv148.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv148.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv148.iHi) (jHiD G2Num.PilotF5c.iv148.j0Num G2Num.PilotF5c.iv148.j0Exp G2Num.PilotF5c.iv148.hNum G2Num.PilotF5c.iv148.hExp) (G2Num.PilotF5c.iv148.j0Exp + G2Num.PilotF5c.iv148.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv148.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv148.iMid) (G2Num.PilotF5c.iv148.j0Num : Int) G2Num.PilotF5c.iv148.j0Exp) = true := by decide +kernel

#print axioms p148

end G2Num.PK4
