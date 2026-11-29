/- G2Num.PK4.P70 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv70, entry 70 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv70

namespace G2Num.PK4

open G2Num.PairsB

theorem p70 :
    (pairsOkArr G2Num.PilotF5c.iv70.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv70.iLo) (jLoD G2Num.PilotF5c.iv70.j0Num G2Num.PilotF5c.iv70.j0Exp G2Num.PilotF5c.iv70.hNum G2Num.PilotF5c.iv70.hExp) (G2Num.PilotF5c.iv70.j0Exp + G2Num.PilotF5c.iv70.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv70.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv70.iHi) (jHiD G2Num.PilotF5c.iv70.j0Num G2Num.PilotF5c.iv70.j0Exp G2Num.PilotF5c.iv70.hNum G2Num.PilotF5c.iv70.hExp) (G2Num.PilotF5c.iv70.j0Exp + G2Num.PilotF5c.iv70.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv70.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv70.iMid) (G2Num.PilotF5c.iv70.j0Num : Int) G2Num.PilotF5c.iv70.j0Exp) = true := by decide +kernel

#print axioms p70

end G2Num.PK4
