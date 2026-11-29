/- G2Num.PK4.P144 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv144, entry 144 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv144

namespace G2Num.PK4

open G2Num.PairsB

theorem p144 :
    (pairsOkArr G2Num.PilotF5c.iv144.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv144.iLo) (jLoD G2Num.PilotF5c.iv144.j0Num G2Num.PilotF5c.iv144.j0Exp G2Num.PilotF5c.iv144.hNum G2Num.PilotF5c.iv144.hExp) (G2Num.PilotF5c.iv144.j0Exp + G2Num.PilotF5c.iv144.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv144.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv144.iHi) (jHiD G2Num.PilotF5c.iv144.j0Num G2Num.PilotF5c.iv144.j0Exp G2Num.PilotF5c.iv144.hNum G2Num.PilotF5c.iv144.hExp) (G2Num.PilotF5c.iv144.j0Exp + G2Num.PilotF5c.iv144.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv144.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv144.iMid) (G2Num.PilotF5c.iv144.j0Num : Int) G2Num.PilotF5c.iv144.j0Exp) = true := by decide +kernel

#print axioms p144

end G2Num.PK4
