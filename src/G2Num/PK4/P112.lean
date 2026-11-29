/- G2Num.PK4.P112 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv112, entry 112 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv112

namespace G2Num.PK4

open G2Num.PairsB

theorem p112 :
    (pairsOkArr G2Num.PilotF5c.iv112.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv112.iLo) (jLoD G2Num.PilotF5c.iv112.j0Num G2Num.PilotF5c.iv112.j0Exp G2Num.PilotF5c.iv112.hNum G2Num.PilotF5c.iv112.hExp) (G2Num.PilotF5c.iv112.j0Exp + G2Num.PilotF5c.iv112.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv112.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv112.iHi) (jHiD G2Num.PilotF5c.iv112.j0Num G2Num.PilotF5c.iv112.j0Exp G2Num.PilotF5c.iv112.hNum G2Num.PilotF5c.iv112.hExp) (G2Num.PilotF5c.iv112.j0Exp + G2Num.PilotF5c.iv112.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv112.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv112.iMid) (G2Num.PilotF5c.iv112.j0Num : Int) G2Num.PilotF5c.iv112.j0Exp) = true := by decide +kernel

#print axioms p112

end G2Num.PK4
