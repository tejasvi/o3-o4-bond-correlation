/- G2Num.PK4.P109 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv109, entry 109 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv109

namespace G2Num.PK4

open G2Num.PairsB

theorem p109 :
    (pairsOkArr G2Num.PilotF5c.iv109.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv109.iLo) (jLoD G2Num.PilotF5c.iv109.j0Num G2Num.PilotF5c.iv109.j0Exp G2Num.PilotF5c.iv109.hNum G2Num.PilotF5c.iv109.hExp) (G2Num.PilotF5c.iv109.j0Exp + G2Num.PilotF5c.iv109.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv109.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv109.iHi) (jHiD G2Num.PilotF5c.iv109.j0Num G2Num.PilotF5c.iv109.j0Exp G2Num.PilotF5c.iv109.hNum G2Num.PilotF5c.iv109.hExp) (G2Num.PilotF5c.iv109.j0Exp + G2Num.PilotF5c.iv109.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv109.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv109.iMid) (G2Num.PilotF5c.iv109.j0Num : Int) G2Num.PilotF5c.iv109.j0Exp) = true := by decide +kernel

#print axioms p109

end G2Num.PK4
