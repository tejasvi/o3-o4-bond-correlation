/- G2Num.PK3.P159 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT159, entry 159 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv159

namespace G2Num.PK3

open G2Num.PairsB

theorem p159 :
    (pairsOkArr G2Num.PilotF5c.ivT159.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT159.iLo) (jLoD G2Num.PilotF5c.ivT159.j0Num G2Num.PilotF5c.ivT159.j0Exp G2Num.PilotF5c.ivT159.hNum G2Num.PilotF5c.ivT159.hExp) (G2Num.PilotF5c.ivT159.j0Exp + G2Num.PilotF5c.ivT159.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT159.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT159.iHi) (jHiD G2Num.PilotF5c.ivT159.j0Num G2Num.PilotF5c.ivT159.j0Exp G2Num.PilotF5c.ivT159.hNum G2Num.PilotF5c.ivT159.hExp) (G2Num.PilotF5c.ivT159.j0Exp + G2Num.PilotF5c.ivT159.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT159.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT159.iMid) (G2Num.PilotF5c.ivT159.j0Num : Int) G2Num.PilotF5c.ivT159.j0Exp) = true := by decide +kernel

#print axioms p159

end G2Num.PK3
