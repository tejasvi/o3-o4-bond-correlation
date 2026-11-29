/- G2Num.PK4.P167 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv167, entry 167 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv167

namespace G2Num.PK4

open G2Num.PairsB

theorem p167 :
    (pairsOkArr G2Num.PilotF5c.iv167.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv167.iLo) (jLoD G2Num.PilotF5c.iv167.j0Num G2Num.PilotF5c.iv167.j0Exp G2Num.PilotF5c.iv167.hNum G2Num.PilotF5c.iv167.hExp) (G2Num.PilotF5c.iv167.j0Exp + G2Num.PilotF5c.iv167.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv167.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv167.iHi) (jHiD G2Num.PilotF5c.iv167.j0Num G2Num.PilotF5c.iv167.j0Exp G2Num.PilotF5c.iv167.hNum G2Num.PilotF5c.iv167.hExp) (G2Num.PilotF5c.iv167.j0Exp + G2Num.PilotF5c.iv167.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv167.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv167.iMid) (G2Num.PilotF5c.iv167.j0Num : Int) G2Num.PilotF5c.iv167.j0Exp) = true := by decide +kernel

#print axioms p167

end G2Num.PK4
