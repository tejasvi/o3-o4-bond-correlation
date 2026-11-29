/- G2Num.PK3.P61 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT61, entry 61 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv61

namespace G2Num.PK3

open G2Num.PairsB

theorem p61 :
    (pairsOkArr G2Num.PilotF5c.ivT61.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT61.iLo) (jLoD G2Num.PilotF5c.ivT61.j0Num G2Num.PilotF5c.ivT61.j0Exp G2Num.PilotF5c.ivT61.hNum G2Num.PilotF5c.ivT61.hExp) (G2Num.PilotF5c.ivT61.j0Exp + G2Num.PilotF5c.ivT61.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT61.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT61.iHi) (jHiD G2Num.PilotF5c.ivT61.j0Num G2Num.PilotF5c.ivT61.j0Exp G2Num.PilotF5c.ivT61.hNum G2Num.PilotF5c.ivT61.hExp) (G2Num.PilotF5c.ivT61.j0Exp + G2Num.PilotF5c.ivT61.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT61.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT61.iMid) (G2Num.PilotF5c.ivT61.j0Num : Int) G2Num.PilotF5c.ivT61.j0Exp) = true := by decide +kernel

#print axioms p61

end G2Num.PK3
