/- G2Num.PK3.P114 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT114, entry 114 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv114

namespace G2Num.PK3

open G2Num.PairsB

theorem p114 :
    (pairsOkArr G2Num.PilotF5c.ivT114.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT114.iLo) (jLoD G2Num.PilotF5c.ivT114.j0Num G2Num.PilotF5c.ivT114.j0Exp G2Num.PilotF5c.ivT114.hNum G2Num.PilotF5c.ivT114.hExp) (G2Num.PilotF5c.ivT114.j0Exp + G2Num.PilotF5c.ivT114.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT114.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT114.iHi) (jHiD G2Num.PilotF5c.ivT114.j0Num G2Num.PilotF5c.ivT114.j0Exp G2Num.PilotF5c.ivT114.hNum G2Num.PilotF5c.ivT114.hExp) (G2Num.PilotF5c.ivT114.j0Exp + G2Num.PilotF5c.ivT114.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT114.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT114.iMid) (G2Num.PilotF5c.ivT114.j0Num : Int) G2Num.PilotF5c.ivT114.j0Exp) = true := by decide +kernel

#print axioms p114

end G2Num.PK3
