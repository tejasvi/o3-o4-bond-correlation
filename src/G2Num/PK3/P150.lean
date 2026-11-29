/- G2Num.PK3.P150 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT150, entry 150 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv150

namespace G2Num.PK3

open G2Num.PairsB

theorem p150 :
    (pairsOkArr G2Num.PilotF5c.ivT150.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT150.iLo) (jLoD G2Num.PilotF5c.ivT150.j0Num G2Num.PilotF5c.ivT150.j0Exp G2Num.PilotF5c.ivT150.hNum G2Num.PilotF5c.ivT150.hExp) (G2Num.PilotF5c.ivT150.j0Exp + G2Num.PilotF5c.ivT150.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT150.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT150.iHi) (jHiD G2Num.PilotF5c.ivT150.j0Num G2Num.PilotF5c.ivT150.j0Exp G2Num.PilotF5c.ivT150.hNum G2Num.PilotF5c.ivT150.hExp) (G2Num.PilotF5c.ivT150.j0Exp + G2Num.PilotF5c.ivT150.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT150.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT150.iMid) (G2Num.PilotF5c.ivT150.j0Num : Int) G2Num.PilotF5c.ivT150.j0Exp) = true := by decide +kernel

#print axioms p150

end G2Num.PK3
