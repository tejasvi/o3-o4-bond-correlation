/- G2Num.PK4.P108 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv108, entry 108 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv108

namespace G2Num.PK4

open G2Num.PairsB

theorem p108 :
    (pairsOkArr G2Num.PilotF5c.iv108.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv108.iLo) (jLoD G2Num.PilotF5c.iv108.j0Num G2Num.PilotF5c.iv108.j0Exp G2Num.PilotF5c.iv108.hNum G2Num.PilotF5c.iv108.hExp) (G2Num.PilotF5c.iv108.j0Exp + G2Num.PilotF5c.iv108.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv108.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv108.iHi) (jHiD G2Num.PilotF5c.iv108.j0Num G2Num.PilotF5c.iv108.j0Exp G2Num.PilotF5c.iv108.hNum G2Num.PilotF5c.iv108.hExp) (G2Num.PilotF5c.iv108.j0Exp + G2Num.PilotF5c.iv108.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv108.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv108.iMid) (G2Num.PilotF5c.iv108.j0Num : Int) G2Num.PilotF5c.iv108.j0Exp) = true := by decide +kernel

#print axioms p108

end G2Num.PK4
