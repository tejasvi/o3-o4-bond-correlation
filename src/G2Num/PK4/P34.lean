/- G2Num.PK4.P34 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv34, entry 34 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv34

namespace G2Num.PK4

open G2Num.PairsB

theorem p34 :
    (pairsOkArr G2Num.PilotF5c.iv34.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv34.iLo) (jLoD G2Num.PilotF5c.iv34.j0Num G2Num.PilotF5c.iv34.j0Exp G2Num.PilotF5c.iv34.hNum G2Num.PilotF5c.iv34.hExp) (G2Num.PilotF5c.iv34.j0Exp + G2Num.PilotF5c.iv34.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv34.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv34.iHi) (jHiD G2Num.PilotF5c.iv34.j0Num G2Num.PilotF5c.iv34.j0Exp G2Num.PilotF5c.iv34.hNum G2Num.PilotF5c.iv34.hExp) (G2Num.PilotF5c.iv34.j0Exp + G2Num.PilotF5c.iv34.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv34.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv34.iMid) (G2Num.PilotF5c.iv34.j0Num : Int) G2Num.PilotF5c.iv34.j0Exp) = true := by decide +kernel

#print axioms p34

end G2Num.PK4
