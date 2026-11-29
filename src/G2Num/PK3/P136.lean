/- G2Num.PK3.P136 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT136, entry 136 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv136

namespace G2Num.PK3

open G2Num.PairsB

theorem p136 :
    (pairsOkArr G2Num.PilotF5c.ivT136.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT136.iLo) (jLoD G2Num.PilotF5c.ivT136.j0Num G2Num.PilotF5c.ivT136.j0Exp G2Num.PilotF5c.ivT136.hNum G2Num.PilotF5c.ivT136.hExp) (G2Num.PilotF5c.ivT136.j0Exp + G2Num.PilotF5c.ivT136.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT136.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT136.iHi) (jHiD G2Num.PilotF5c.ivT136.j0Num G2Num.PilotF5c.ivT136.j0Exp G2Num.PilotF5c.ivT136.hNum G2Num.PilotF5c.ivT136.hExp) (G2Num.PilotF5c.ivT136.j0Exp + G2Num.PilotF5c.ivT136.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT136.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT136.iMid) (G2Num.PilotF5c.ivT136.j0Num : Int) G2Num.PilotF5c.ivT136.j0Exp) = true := by decide +kernel

#print axioms p136

end G2Num.PK3
