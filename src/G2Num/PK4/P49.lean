/- G2Num.PK4.P49 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv49, entry 49 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv49

namespace G2Num.PK4

open G2Num.PairsB

theorem p49 :
    (pairsOkArr G2Num.PilotF5c.iv49.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv49.iLo) (jLoD G2Num.PilotF5c.iv49.j0Num G2Num.PilotF5c.iv49.j0Exp G2Num.PilotF5c.iv49.hNum G2Num.PilotF5c.iv49.hExp) (G2Num.PilotF5c.iv49.j0Exp + G2Num.PilotF5c.iv49.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv49.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv49.iHi) (jHiD G2Num.PilotF5c.iv49.j0Num G2Num.PilotF5c.iv49.j0Exp G2Num.PilotF5c.iv49.hNum G2Num.PilotF5c.iv49.hExp) (G2Num.PilotF5c.iv49.j0Exp + G2Num.PilotF5c.iv49.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv49.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv49.iMid) (G2Num.PilotF5c.iv49.j0Num : Int) G2Num.PilotF5c.iv49.j0Exp) = true := by decide +kernel

#print axioms p49

end G2Num.PK4
