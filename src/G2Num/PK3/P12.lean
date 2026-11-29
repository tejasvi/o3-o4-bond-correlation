/- G2Num.PK3.P12 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT12, entry 12 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv12

namespace G2Num.PK3

open G2Num.PairsB

theorem p12 :
    (pairsOkArr G2Num.PilotF5c.ivT12.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT12.iLo) (jLoD G2Num.PilotF5c.ivT12.j0Num G2Num.PilotF5c.ivT12.j0Exp G2Num.PilotF5c.ivT12.hNum G2Num.PilotF5c.ivT12.hExp) (G2Num.PilotF5c.ivT12.j0Exp + G2Num.PilotF5c.ivT12.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT12.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT12.iHi) (jHiD G2Num.PilotF5c.ivT12.j0Num G2Num.PilotF5c.ivT12.j0Exp G2Num.PilotF5c.ivT12.hNum G2Num.PilotF5c.ivT12.hExp) (G2Num.PilotF5c.ivT12.j0Exp + G2Num.PilotF5c.ivT12.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT12.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT12.iMid) (G2Num.PilotF5c.ivT12.j0Num : Int) G2Num.PilotF5c.ivT12.j0Exp) = true := by decide +kernel

#print axioms p12

end G2Num.PK3
