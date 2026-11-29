/- G2Num.PK4.P123 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv123, entry 123 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv123

namespace G2Num.PK4

open G2Num.PairsB

theorem p123 :
    (pairsOkArr G2Num.PilotF5c.iv123.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv123.iLo) (jLoD G2Num.PilotF5c.iv123.j0Num G2Num.PilotF5c.iv123.j0Exp G2Num.PilotF5c.iv123.hNum G2Num.PilotF5c.iv123.hExp) (G2Num.PilotF5c.iv123.j0Exp + G2Num.PilotF5c.iv123.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv123.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv123.iHi) (jHiD G2Num.PilotF5c.iv123.j0Num G2Num.PilotF5c.iv123.j0Exp G2Num.PilotF5c.iv123.hNum G2Num.PilotF5c.iv123.hExp) (G2Num.PilotF5c.iv123.j0Exp + G2Num.PilotF5c.iv123.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv123.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv123.iMid) (G2Num.PilotF5c.iv123.j0Num : Int) G2Num.PilotF5c.iv123.j0Exp) = true := by decide +kernel

#print axioms p123

end G2Num.PK4
