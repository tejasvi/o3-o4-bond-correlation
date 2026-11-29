/- G2Num.PK4.P36 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv36, entry 36 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv36

namespace G2Num.PK4

open G2Num.PairsB

theorem p36 :
    (pairsOkArr G2Num.PilotF5c.iv36.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv36.iLo) (jLoD G2Num.PilotF5c.iv36.j0Num G2Num.PilotF5c.iv36.j0Exp G2Num.PilotF5c.iv36.hNum G2Num.PilotF5c.iv36.hExp) (G2Num.PilotF5c.iv36.j0Exp + G2Num.PilotF5c.iv36.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv36.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv36.iHi) (jHiD G2Num.PilotF5c.iv36.j0Num G2Num.PilotF5c.iv36.j0Exp G2Num.PilotF5c.iv36.hNum G2Num.PilotF5c.iv36.hExp) (G2Num.PilotF5c.iv36.j0Exp + G2Num.PilotF5c.iv36.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv36.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv36.iMid) (G2Num.PilotF5c.iv36.j0Num : Int) G2Num.PilotF5c.iv36.j0Exp) = true := by decide +kernel

#print axioms p36

end G2Num.PK4
