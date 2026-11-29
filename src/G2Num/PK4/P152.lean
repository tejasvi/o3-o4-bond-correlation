/- G2Num.PK4.P152 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv152, entry 152 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv152

namespace G2Num.PK4

open G2Num.PairsB

theorem p152 :
    (pairsOkArr G2Num.PilotF5c.iv152.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv152.iLo) (jLoD G2Num.PilotF5c.iv152.j0Num G2Num.PilotF5c.iv152.j0Exp G2Num.PilotF5c.iv152.hNum G2Num.PilotF5c.iv152.hExp) (G2Num.PilotF5c.iv152.j0Exp + G2Num.PilotF5c.iv152.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv152.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv152.iHi) (jHiD G2Num.PilotF5c.iv152.j0Num G2Num.PilotF5c.iv152.j0Exp G2Num.PilotF5c.iv152.hNum G2Num.PilotF5c.iv152.hExp) (G2Num.PilotF5c.iv152.j0Exp + G2Num.PilotF5c.iv152.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv152.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv152.iMid) (G2Num.PilotF5c.iv152.j0Num : Int) G2Num.PilotF5c.iv152.j0Exp) = true := by decide +kernel

#print axioms p152

end G2Num.PK4
