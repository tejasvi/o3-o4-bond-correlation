/- G2Num.PK4.P26 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv26, entry 26 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv26

namespace G2Num.PK4

open G2Num.PairsB

theorem p26 :
    (pairsOkArr G2Num.PilotF5c.iv26.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv26.iLo) (jLoD G2Num.PilotF5c.iv26.j0Num G2Num.PilotF5c.iv26.j0Exp G2Num.PilotF5c.iv26.hNum G2Num.PilotF5c.iv26.hExp) (G2Num.PilotF5c.iv26.j0Exp + G2Num.PilotF5c.iv26.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv26.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv26.iHi) (jHiD G2Num.PilotF5c.iv26.j0Num G2Num.PilotF5c.iv26.j0Exp G2Num.PilotF5c.iv26.hNum G2Num.PilotF5c.iv26.hExp) (G2Num.PilotF5c.iv26.j0Exp + G2Num.PilotF5c.iv26.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv26.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv26.iMid) (G2Num.PilotF5c.iv26.j0Num : Int) G2Num.PilotF5c.iv26.j0Exp) = true := by decide +kernel

#print axioms p26

end G2Num.PK4
