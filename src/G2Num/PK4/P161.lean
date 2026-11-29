/- G2Num.PK4.P161 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv161, entry 161 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv161

namespace G2Num.PK4

open G2Num.PairsB

theorem p161 :
    (pairsOkArr G2Num.PilotF5c.iv161.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv161.iLo) (jLoD G2Num.PilotF5c.iv161.j0Num G2Num.PilotF5c.iv161.j0Exp G2Num.PilotF5c.iv161.hNum G2Num.PilotF5c.iv161.hExp) (G2Num.PilotF5c.iv161.j0Exp + G2Num.PilotF5c.iv161.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv161.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv161.iHi) (jHiD G2Num.PilotF5c.iv161.j0Num G2Num.PilotF5c.iv161.j0Exp G2Num.PilotF5c.iv161.hNum G2Num.PilotF5c.iv161.hExp) (G2Num.PilotF5c.iv161.j0Exp + G2Num.PilotF5c.iv161.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv161.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv161.iMid) (G2Num.PilotF5c.iv161.j0Num : Int) G2Num.PilotF5c.iv161.j0Exp) = true := by decide +kernel

#print axioms p161

end G2Num.PK4
