/- G2Num.PK3.P116 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT116, entry 116 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv116

namespace G2Num.PK3

open G2Num.PairsB

theorem p116 :
    (pairsOkArr G2Num.PilotF5c.ivT116.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT116.iLo) (jLoD G2Num.PilotF5c.ivT116.j0Num G2Num.PilotF5c.ivT116.j0Exp G2Num.PilotF5c.ivT116.hNum G2Num.PilotF5c.ivT116.hExp) (G2Num.PilotF5c.ivT116.j0Exp + G2Num.PilotF5c.ivT116.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT116.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT116.iHi) (jHiD G2Num.PilotF5c.ivT116.j0Num G2Num.PilotF5c.ivT116.j0Exp G2Num.PilotF5c.ivT116.hNum G2Num.PilotF5c.ivT116.hExp) (G2Num.PilotF5c.ivT116.j0Exp + G2Num.PilotF5c.ivT116.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT116.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT116.iMid) (G2Num.PilotF5c.ivT116.j0Num : Int) G2Num.PilotF5c.ivT116.j0Exp) = true := by decide +kernel

#print axioms p116

end G2Num.PK3
