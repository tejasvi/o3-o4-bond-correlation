/- G2Num.PK3.P56 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT56, entry 56 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv56

namespace G2Num.PK3

open G2Num.PairsB

theorem p56 :
    (pairsOkArr G2Num.PilotF5c.ivT56.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT56.iLo) (jLoD G2Num.PilotF5c.ivT56.j0Num G2Num.PilotF5c.ivT56.j0Exp G2Num.PilotF5c.ivT56.hNum G2Num.PilotF5c.ivT56.hExp) (G2Num.PilotF5c.ivT56.j0Exp + G2Num.PilotF5c.ivT56.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT56.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT56.iHi) (jHiD G2Num.PilotF5c.ivT56.j0Num G2Num.PilotF5c.ivT56.j0Exp G2Num.PilotF5c.ivT56.hNum G2Num.PilotF5c.ivT56.hExp) (G2Num.PilotF5c.ivT56.j0Exp + G2Num.PilotF5c.ivT56.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT56.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT56.iMid) (G2Num.PilotF5c.ivT56.j0Num : Int) G2Num.PilotF5c.ivT56.j0Exp) = true := by decide +kernel

#print axioms p56

end G2Num.PK3
