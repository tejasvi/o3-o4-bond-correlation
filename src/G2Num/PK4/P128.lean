/- G2Num.PK4.P128 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv128, entry 128 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv128

namespace G2Num.PK4

open G2Num.PairsB

theorem p128 :
    (pairsOkArr G2Num.PilotF5c.iv128.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv128.iLo) (jLoD G2Num.PilotF5c.iv128.j0Num G2Num.PilotF5c.iv128.j0Exp G2Num.PilotF5c.iv128.hNum G2Num.PilotF5c.iv128.hExp) (G2Num.PilotF5c.iv128.j0Exp + G2Num.PilotF5c.iv128.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv128.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv128.iHi) (jHiD G2Num.PilotF5c.iv128.j0Num G2Num.PilotF5c.iv128.j0Exp G2Num.PilotF5c.iv128.hNum G2Num.PilotF5c.iv128.hExp) (G2Num.PilotF5c.iv128.j0Exp + G2Num.PilotF5c.iv128.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv128.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv128.iMid) (G2Num.PilotF5c.iv128.j0Num : Int) G2Num.PilotF5c.iv128.j0Exp) = true := by decide +kernel

#print axioms p128

end G2Num.PK4
