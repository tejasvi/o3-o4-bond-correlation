/- G2Num.PK3.P71 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT71, entry 71 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv71

namespace G2Num.PK3

open G2Num.PairsB

theorem p71 :
    (pairsOkArr G2Num.PilotF5c.ivT71.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT71.iLo) (jLoD G2Num.PilotF5c.ivT71.j0Num G2Num.PilotF5c.ivT71.j0Exp G2Num.PilotF5c.ivT71.hNum G2Num.PilotF5c.ivT71.hExp) (G2Num.PilotF5c.ivT71.j0Exp + G2Num.PilotF5c.ivT71.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT71.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT71.iHi) (jHiD G2Num.PilotF5c.ivT71.j0Num G2Num.PilotF5c.ivT71.j0Exp G2Num.PilotF5c.ivT71.hNum G2Num.PilotF5c.ivT71.hExp) (G2Num.PilotF5c.ivT71.j0Exp + G2Num.PilotF5c.ivT71.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT71.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT71.iMid) (G2Num.PilotF5c.ivT71.j0Num : Int) G2Num.PilotF5c.ivT71.j0Exp) = true := by decide +kernel

#print axioms p71

end G2Num.PK3
