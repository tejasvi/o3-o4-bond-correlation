/- G2Num.PK3.P35 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT35, entry 35 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv35

namespace G2Num.PK3

open G2Num.PairsB

theorem p35 :
    (pairsOkArr G2Num.PilotF5c.ivT35.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT35.iLo) (jLoD G2Num.PilotF5c.ivT35.j0Num G2Num.PilotF5c.ivT35.j0Exp G2Num.PilotF5c.ivT35.hNum G2Num.PilotF5c.ivT35.hExp) (G2Num.PilotF5c.ivT35.j0Exp + G2Num.PilotF5c.ivT35.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT35.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT35.iHi) (jHiD G2Num.PilotF5c.ivT35.j0Num G2Num.PilotF5c.ivT35.j0Exp G2Num.PilotF5c.ivT35.hNum G2Num.PilotF5c.ivT35.hExp) (G2Num.PilotF5c.ivT35.j0Exp + G2Num.PilotF5c.ivT35.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT35.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT35.iMid) (G2Num.PilotF5c.ivT35.j0Num : Int) G2Num.PilotF5c.ivT35.j0Exp) = true := by decide +kernel

#print axioms p35

end G2Num.PK3
