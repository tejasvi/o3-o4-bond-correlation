/- G2Num.PK4.P117 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv117, entry 117 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv117

namespace G2Num.PK4

open G2Num.PairsB

theorem p117 :
    (pairsOkArr G2Num.PilotF5c.iv117.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv117.iLo) (jLoD G2Num.PilotF5c.iv117.j0Num G2Num.PilotF5c.iv117.j0Exp G2Num.PilotF5c.iv117.hNum G2Num.PilotF5c.iv117.hExp) (G2Num.PilotF5c.iv117.j0Exp + G2Num.PilotF5c.iv117.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv117.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv117.iHi) (jHiD G2Num.PilotF5c.iv117.j0Num G2Num.PilotF5c.iv117.j0Exp G2Num.PilotF5c.iv117.hNum G2Num.PilotF5c.iv117.hExp) (G2Num.PilotF5c.iv117.j0Exp + G2Num.PilotF5c.iv117.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv117.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv117.iMid) (G2Num.PilotF5c.iv117.j0Num : Int) G2Num.PilotF5c.iv117.j0Exp) = true := by decide +kernel

#print axioms p117

end G2Num.PK4
