/- G2Num.PK4.P133 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv133, entry 133 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv133

namespace G2Num.PK4

open G2Num.PairsB

theorem p133 :
    (pairsOkArr G2Num.PilotF5c.iv133.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv133.iLo) (jLoD G2Num.PilotF5c.iv133.j0Num G2Num.PilotF5c.iv133.j0Exp G2Num.PilotF5c.iv133.hNum G2Num.PilotF5c.iv133.hExp) (G2Num.PilotF5c.iv133.j0Exp + G2Num.PilotF5c.iv133.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv133.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv133.iHi) (jHiD G2Num.PilotF5c.iv133.j0Num G2Num.PilotF5c.iv133.j0Exp G2Num.PilotF5c.iv133.hNum G2Num.PilotF5c.iv133.hExp) (G2Num.PilotF5c.iv133.j0Exp + G2Num.PilotF5c.iv133.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv133.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv133.iMid) (G2Num.PilotF5c.iv133.j0Num : Int) G2Num.PilotF5c.iv133.j0Exp) = true := by decide +kernel

#print axioms p133

end G2Num.PK4
