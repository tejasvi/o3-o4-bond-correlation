/- G2Num.PK3.P6 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT6, entry 6 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv6

namespace G2Num.PK3

open G2Num.PairsB

theorem p6 :
    (pairsOkArr G2Num.PilotF5c.ivT6.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT6.iLo) (jLoD G2Num.PilotF5c.ivT6.j0Num G2Num.PilotF5c.ivT6.j0Exp G2Num.PilotF5c.ivT6.hNum G2Num.PilotF5c.ivT6.hExp) (G2Num.PilotF5c.ivT6.j0Exp + G2Num.PilotF5c.ivT6.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT6.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT6.iHi) (jHiD G2Num.PilotF5c.ivT6.j0Num G2Num.PilotF5c.ivT6.j0Exp G2Num.PilotF5c.ivT6.hNum G2Num.PilotF5c.ivT6.hExp) (G2Num.PilotF5c.ivT6.j0Exp + G2Num.PilotF5c.ivT6.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT6.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT6.iMid) (G2Num.PilotF5c.ivT6.j0Num : Int) G2Num.PilotF5c.ivT6.j0Exp) = true := by decide +kernel

#print axioms p6

end G2Num.PK3
