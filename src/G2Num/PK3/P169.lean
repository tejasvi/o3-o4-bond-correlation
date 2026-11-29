/- G2Num.PK3.P169 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT169, entry 169 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv169

namespace G2Num.PK3

open G2Num.PairsB

theorem p169 :
    (pairsOkArr G2Num.PilotF5c.ivT169.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT169.iLo) (jLoD G2Num.PilotF5c.ivT169.j0Num G2Num.PilotF5c.ivT169.j0Exp G2Num.PilotF5c.ivT169.hNum G2Num.PilotF5c.ivT169.hExp) (G2Num.PilotF5c.ivT169.j0Exp + G2Num.PilotF5c.ivT169.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT169.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT169.iHi) (jHiD G2Num.PilotF5c.ivT169.j0Num G2Num.PilotF5c.ivT169.j0Exp G2Num.PilotF5c.ivT169.hNum G2Num.PilotF5c.ivT169.hExp) (G2Num.PilotF5c.ivT169.j0Exp + G2Num.PilotF5c.ivT169.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT169.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT169.iMid) (G2Num.PilotF5c.ivT169.j0Num : Int) G2Num.PilotF5c.ivT169.j0Exp) = true := by decide +kernel

#print axioms p169

end G2Num.PK3
