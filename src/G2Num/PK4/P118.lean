/- G2Num.PK4.P118 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv118, entry 118 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv118

namespace G2Num.PK4

open G2Num.PairsB

theorem p118 :
    (pairsOkArr G2Num.PilotF5c.iv118.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv118.iLo) (jLoD G2Num.PilotF5c.iv118.j0Num G2Num.PilotF5c.iv118.j0Exp G2Num.PilotF5c.iv118.hNum G2Num.PilotF5c.iv118.hExp) (G2Num.PilotF5c.iv118.j0Exp + G2Num.PilotF5c.iv118.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv118.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv118.iHi) (jHiD G2Num.PilotF5c.iv118.j0Num G2Num.PilotF5c.iv118.j0Exp G2Num.PilotF5c.iv118.hNum G2Num.PilotF5c.iv118.hExp) (G2Num.PilotF5c.iv118.j0Exp + G2Num.PilotF5c.iv118.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv118.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv118.iMid) (G2Num.PilotF5c.iv118.j0Num : Int) G2Num.PilotF5c.iv118.j0Exp) = true := by decide +kernel

#print axioms p118

end G2Num.PK4
