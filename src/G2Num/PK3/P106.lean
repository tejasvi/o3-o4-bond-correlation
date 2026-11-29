/- G2Num.PK3.P106 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT106, entry 106 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv106

namespace G2Num.PK3

open G2Num.PairsB

theorem p106 :
    (pairsOkArr G2Num.PilotF5c.ivT106.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT106.iLo) (jLoD G2Num.PilotF5c.ivT106.j0Num G2Num.PilotF5c.ivT106.j0Exp G2Num.PilotF5c.ivT106.hNum G2Num.PilotF5c.ivT106.hExp) (G2Num.PilotF5c.ivT106.j0Exp + G2Num.PilotF5c.ivT106.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT106.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT106.iHi) (jHiD G2Num.PilotF5c.ivT106.j0Num G2Num.PilotF5c.ivT106.j0Exp G2Num.PilotF5c.ivT106.hNum G2Num.PilotF5c.ivT106.hExp) (G2Num.PilotF5c.ivT106.j0Exp + G2Num.PilotF5c.ivT106.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT106.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT106.iMid) (G2Num.PilotF5c.ivT106.j0Num : Int) G2Num.PilotF5c.ivT106.j0Exp) = true := by decide +kernel

#print axioms p106

end G2Num.PK3
