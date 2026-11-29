/- G2Num.PK3.P182 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT182, entry 182 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv182

namespace G2Num.PK3

open G2Num.PairsB

theorem p182 :
    (pairsOkArr G2Num.PilotF5c.ivT182.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT182.iLo) (jLoD G2Num.PilotF5c.ivT182.j0Num G2Num.PilotF5c.ivT182.j0Exp G2Num.PilotF5c.ivT182.hNum G2Num.PilotF5c.ivT182.hExp) (G2Num.PilotF5c.ivT182.j0Exp + G2Num.PilotF5c.ivT182.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT182.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT182.iHi) (jHiD G2Num.PilotF5c.ivT182.j0Num G2Num.PilotF5c.ivT182.j0Exp G2Num.PilotF5c.ivT182.hNum G2Num.PilotF5c.ivT182.hExp) (G2Num.PilotF5c.ivT182.j0Exp + G2Num.PilotF5c.ivT182.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT182.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT182.iMid) (G2Num.PilotF5c.ivT182.j0Num : Int) G2Num.PilotF5c.ivT182.j0Exp) = true := by decide +kernel

#print axioms p182

end G2Num.PK3
