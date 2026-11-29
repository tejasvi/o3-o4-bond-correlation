/- G2Num.PK3.P22 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT22, entry 22 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv22

namespace G2Num.PK3

open G2Num.PairsB

theorem p22 :
    (pairsOkArr G2Num.PilotF5c.ivT22.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT22.iLo) (jLoD G2Num.PilotF5c.ivT22.j0Num G2Num.PilotF5c.ivT22.j0Exp G2Num.PilotF5c.ivT22.hNum G2Num.PilotF5c.ivT22.hExp) (G2Num.PilotF5c.ivT22.j0Exp + G2Num.PilotF5c.ivT22.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT22.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT22.iHi) (jHiD G2Num.PilotF5c.ivT22.j0Num G2Num.PilotF5c.ivT22.j0Exp G2Num.PilotF5c.ivT22.hNum G2Num.PilotF5c.ivT22.hExp) (G2Num.PilotF5c.ivT22.j0Exp + G2Num.PilotF5c.ivT22.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT22.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT22.iMid) (G2Num.PilotF5c.ivT22.j0Num : Int) G2Num.PilotF5c.ivT22.j0Exp) = true := by decide +kernel

#print axioms p22

end G2Num.PK3
