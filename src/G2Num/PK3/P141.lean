/- G2Num.PK3.P141 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT141, entry 141 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv141

namespace G2Num.PK3

open G2Num.PairsB

theorem p141 :
    (pairsOkArr G2Num.PilotF5c.ivT141.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT141.iLo) (jLoD G2Num.PilotF5c.ivT141.j0Num G2Num.PilotF5c.ivT141.j0Exp G2Num.PilotF5c.ivT141.hNum G2Num.PilotF5c.ivT141.hExp) (G2Num.PilotF5c.ivT141.j0Exp + G2Num.PilotF5c.ivT141.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT141.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT141.iHi) (jHiD G2Num.PilotF5c.ivT141.j0Num G2Num.PilotF5c.ivT141.j0Exp G2Num.PilotF5c.ivT141.hNum G2Num.PilotF5c.ivT141.hExp) (G2Num.PilotF5c.ivT141.j0Exp + G2Num.PilotF5c.ivT141.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT141.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT141.iMid) (G2Num.PilotF5c.ivT141.j0Num : Int) G2Num.PilotF5c.ivT141.j0Exp) = true := by decide +kernel

#print axioms p141

end G2Num.PK3
