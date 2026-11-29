/- G2Num.PK3.P31 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT31, entry 31 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv31

namespace G2Num.PK3

open G2Num.PairsB

theorem p31 :
    (pairsOkArr G2Num.PilotF5c.ivT31.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT31.iLo) (jLoD G2Num.PilotF5c.ivT31.j0Num G2Num.PilotF5c.ivT31.j0Exp G2Num.PilotF5c.ivT31.hNum G2Num.PilotF5c.ivT31.hExp) (G2Num.PilotF5c.ivT31.j0Exp + G2Num.PilotF5c.ivT31.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT31.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT31.iHi) (jHiD G2Num.PilotF5c.ivT31.j0Num G2Num.PilotF5c.ivT31.j0Exp G2Num.PilotF5c.ivT31.hNum G2Num.PilotF5c.ivT31.hExp) (G2Num.PilotF5c.ivT31.j0Exp + G2Num.PilotF5c.ivT31.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT31.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT31.iMid) (G2Num.PilotF5c.ivT31.j0Num : Int) G2Num.PilotF5c.ivT31.j0Exp) = true := by decide +kernel

#print axioms p31

end G2Num.PK3
