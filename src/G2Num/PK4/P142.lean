/- G2Num.PK4.P142 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv142, entry 142 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv142

namespace G2Num.PK4

open G2Num.PairsB

theorem p142 :
    (pairsOkArr G2Num.PilotF5c.iv142.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv142.iLo) (jLoD G2Num.PilotF5c.iv142.j0Num G2Num.PilotF5c.iv142.j0Exp G2Num.PilotF5c.iv142.hNum G2Num.PilotF5c.iv142.hExp) (G2Num.PilotF5c.iv142.j0Exp + G2Num.PilotF5c.iv142.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv142.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv142.iHi) (jHiD G2Num.PilotF5c.iv142.j0Num G2Num.PilotF5c.iv142.j0Exp G2Num.PilotF5c.iv142.hNum G2Num.PilotF5c.iv142.hExp) (G2Num.PilotF5c.iv142.j0Exp + G2Num.PilotF5c.iv142.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv142.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv142.iMid) (G2Num.PilotF5c.iv142.j0Num : Int) G2Num.PilotF5c.iv142.j0Exp) = true := by decide +kernel

#print axioms p142

end G2Num.PK4
