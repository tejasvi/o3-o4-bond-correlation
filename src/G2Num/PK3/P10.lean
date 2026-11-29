/- G2Num.PK3.P10 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT10, entry 10 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv10

namespace G2Num.PK3

open G2Num.PairsB

theorem p10 :
    (pairsOkArr G2Num.PilotF5c.ivT10.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT10.iLo) (jLoD G2Num.PilotF5c.ivT10.j0Num G2Num.PilotF5c.ivT10.j0Exp G2Num.PilotF5c.ivT10.hNum G2Num.PilotF5c.ivT10.hExp) (G2Num.PilotF5c.ivT10.j0Exp + G2Num.PilotF5c.ivT10.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT10.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT10.iHi) (jHiD G2Num.PilotF5c.ivT10.j0Num G2Num.PilotF5c.ivT10.j0Exp G2Num.PilotF5c.ivT10.hNum G2Num.PilotF5c.ivT10.hExp) (G2Num.PilotF5c.ivT10.j0Exp + G2Num.PilotF5c.ivT10.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT10.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT10.iMid) (G2Num.PilotF5c.ivT10.j0Num : Int) G2Num.PilotF5c.ivT10.j0Exp) = true := by decide +kernel

#print axioms p10

end G2Num.PK3
