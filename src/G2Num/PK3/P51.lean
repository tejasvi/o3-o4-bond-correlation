/- G2Num.PK3.P51 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT51, entry 51 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv51

namespace G2Num.PK3

open G2Num.PairsB

theorem p51 :
    (pairsOkArr G2Num.PilotF5c.ivT51.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT51.iLo) (jLoD G2Num.PilotF5c.ivT51.j0Num G2Num.PilotF5c.ivT51.j0Exp G2Num.PilotF5c.ivT51.hNum G2Num.PilotF5c.ivT51.hExp) (G2Num.PilotF5c.ivT51.j0Exp + G2Num.PilotF5c.ivT51.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT51.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT51.iHi) (jHiD G2Num.PilotF5c.ivT51.j0Num G2Num.PilotF5c.ivT51.j0Exp G2Num.PilotF5c.ivT51.hNum G2Num.PilotF5c.ivT51.hExp) (G2Num.PilotF5c.ivT51.j0Exp + G2Num.PilotF5c.ivT51.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT51.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT51.iMid) (G2Num.PilotF5c.ivT51.j0Num : Int) G2Num.PilotF5c.ivT51.j0Exp) = true := by decide +kernel

#print axioms p51

end G2Num.PK3
