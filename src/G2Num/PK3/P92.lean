/- G2Num.PK3.P92 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT92, entry 92 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv92

namespace G2Num.PK3

open G2Num.PairsB

theorem p92 :
    (pairsOkArr G2Num.PilotF5c.ivT92.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT92.iLo) (jLoD G2Num.PilotF5c.ivT92.j0Num G2Num.PilotF5c.ivT92.j0Exp G2Num.PilotF5c.ivT92.hNum G2Num.PilotF5c.ivT92.hExp) (G2Num.PilotF5c.ivT92.j0Exp + G2Num.PilotF5c.ivT92.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT92.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT92.iHi) (jHiD G2Num.PilotF5c.ivT92.j0Num G2Num.PilotF5c.ivT92.j0Exp G2Num.PilotF5c.ivT92.hNum G2Num.PilotF5c.ivT92.hExp) (G2Num.PilotF5c.ivT92.j0Exp + G2Num.PilotF5c.ivT92.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT92.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT92.iMid) (G2Num.PilotF5c.ivT92.j0Num : Int) G2Num.PilotF5c.ivT92.j0Exp) = true := by decide +kernel

#print axioms p92

end G2Num.PK3
