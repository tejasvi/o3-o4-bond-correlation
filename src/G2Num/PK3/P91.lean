/- G2Num.PK3.P91 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT91, entry 91 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv91

namespace G2Num.PK3

open G2Num.PairsB

theorem p91 :
    (pairsOkArr G2Num.PilotF5c.ivT91.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT91.iLo) (jLoD G2Num.PilotF5c.ivT91.j0Num G2Num.PilotF5c.ivT91.j0Exp G2Num.PilotF5c.ivT91.hNum G2Num.PilotF5c.ivT91.hExp) (G2Num.PilotF5c.ivT91.j0Exp + G2Num.PilotF5c.ivT91.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT91.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT91.iHi) (jHiD G2Num.PilotF5c.ivT91.j0Num G2Num.PilotF5c.ivT91.j0Exp G2Num.PilotF5c.ivT91.hNum G2Num.PilotF5c.ivT91.hExp) (G2Num.PilotF5c.ivT91.j0Exp + G2Num.PilotF5c.ivT91.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT91.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT91.iMid) (G2Num.PilotF5c.ivT91.j0Num : Int) G2Num.PilotF5c.ivT91.j0Exp) = true := by decide +kernel

#print axioms p91

end G2Num.PK3
