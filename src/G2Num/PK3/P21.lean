/- G2Num.PK3.P21 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT21, entry 21 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv21

namespace G2Num.PK3

open G2Num.PairsB

theorem p21 :
    (pairsOkArr G2Num.PilotF5c.ivT21.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT21.iLo) (jLoD G2Num.PilotF5c.ivT21.j0Num G2Num.PilotF5c.ivT21.j0Exp G2Num.PilotF5c.ivT21.hNum G2Num.PilotF5c.ivT21.hExp) (G2Num.PilotF5c.ivT21.j0Exp + G2Num.PilotF5c.ivT21.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT21.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT21.iHi) (jHiD G2Num.PilotF5c.ivT21.j0Num G2Num.PilotF5c.ivT21.j0Exp G2Num.PilotF5c.ivT21.hNum G2Num.PilotF5c.ivT21.hExp) (G2Num.PilotF5c.ivT21.j0Exp + G2Num.PilotF5c.ivT21.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT21.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT21.iMid) (G2Num.PilotF5c.ivT21.j0Num : Int) G2Num.PilotF5c.ivT21.j0Exp) = true := by decide +kernel

#print axioms p21

end G2Num.PK3
