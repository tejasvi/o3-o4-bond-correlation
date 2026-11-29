/- G2Num.PK3.P138 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT138, entry 138 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv138

namespace G2Num.PK3

open G2Num.PairsB

theorem p138 :
    (pairsOkArr G2Num.PilotF5c.ivT138.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT138.iLo) (jLoD G2Num.PilotF5c.ivT138.j0Num G2Num.PilotF5c.ivT138.j0Exp G2Num.PilotF5c.ivT138.hNum G2Num.PilotF5c.ivT138.hExp) (G2Num.PilotF5c.ivT138.j0Exp + G2Num.PilotF5c.ivT138.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT138.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT138.iHi) (jHiD G2Num.PilotF5c.ivT138.j0Num G2Num.PilotF5c.ivT138.j0Exp G2Num.PilotF5c.ivT138.hNum G2Num.PilotF5c.ivT138.hExp) (G2Num.PilotF5c.ivT138.j0Exp + G2Num.PilotF5c.ivT138.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT138.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT138.iMid) (G2Num.PilotF5c.ivT138.j0Num : Int) G2Num.PilotF5c.ivT138.j0Exp) = true := by decide +kernel

#print axioms p138

end G2Num.PK3
