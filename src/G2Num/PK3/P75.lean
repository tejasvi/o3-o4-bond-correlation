/- G2Num.PK3.P75 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT75, entry 75 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv75

namespace G2Num.PK3

open G2Num.PairsB

theorem p75 :
    (pairsOkArr G2Num.PilotF5c.ivT75.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT75.iLo) (jLoD G2Num.PilotF5c.ivT75.j0Num G2Num.PilotF5c.ivT75.j0Exp G2Num.PilotF5c.ivT75.hNum G2Num.PilotF5c.ivT75.hExp) (G2Num.PilotF5c.ivT75.j0Exp + G2Num.PilotF5c.ivT75.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT75.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT75.iHi) (jHiD G2Num.PilotF5c.ivT75.j0Num G2Num.PilotF5c.ivT75.j0Exp G2Num.PilotF5c.ivT75.hNum G2Num.PilotF5c.ivT75.hExp) (G2Num.PilotF5c.ivT75.j0Exp + G2Num.PilotF5c.ivT75.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT75.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT75.iMid) (G2Num.PilotF5c.ivT75.j0Num : Int) G2Num.PilotF5c.ivT75.j0Exp) = true := by decide +kernel

#print axioms p75

end G2Num.PK3
