/- G2Num.PK3.P186 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT186, entry 186 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv186

namespace G2Num.PK3

open G2Num.PairsB

theorem p186 :
    (pairsOkArr G2Num.PilotF5c.ivT186.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT186.iLo) (jLoD G2Num.PilotF5c.ivT186.j0Num G2Num.PilotF5c.ivT186.j0Exp G2Num.PilotF5c.ivT186.hNum G2Num.PilotF5c.ivT186.hExp) (G2Num.PilotF5c.ivT186.j0Exp + G2Num.PilotF5c.ivT186.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT186.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT186.iHi) (jHiD G2Num.PilotF5c.ivT186.j0Num G2Num.PilotF5c.ivT186.j0Exp G2Num.PilotF5c.ivT186.hNum G2Num.PilotF5c.ivT186.hExp) (G2Num.PilotF5c.ivT186.j0Exp + G2Num.PilotF5c.ivT186.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT186.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT186.iMid) (G2Num.PilotF5c.ivT186.j0Num : Int) G2Num.PilotF5c.ivT186.j0Exp) = true := by decide +kernel

#print axioms p186

end G2Num.PK3
