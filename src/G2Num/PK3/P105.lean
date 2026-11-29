/- G2Num.PK3.P105 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT105, entry 105 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv105

namespace G2Num.PK3

open G2Num.PairsB

theorem p105 :
    (pairsOkArr G2Num.PilotF5c.ivT105.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT105.iLo) (jLoD G2Num.PilotF5c.ivT105.j0Num G2Num.PilotF5c.ivT105.j0Exp G2Num.PilotF5c.ivT105.hNum G2Num.PilotF5c.ivT105.hExp) (G2Num.PilotF5c.ivT105.j0Exp + G2Num.PilotF5c.ivT105.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT105.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT105.iHi) (jHiD G2Num.PilotF5c.ivT105.j0Num G2Num.PilotF5c.ivT105.j0Exp G2Num.PilotF5c.ivT105.hNum G2Num.PilotF5c.ivT105.hExp) (G2Num.PilotF5c.ivT105.j0Exp + G2Num.PilotF5c.ivT105.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT105.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT105.iMid) (G2Num.PilotF5c.ivT105.j0Num : Int) G2Num.PilotF5c.ivT105.j0Exp) = true := by decide +kernel

#print axioms p105

end G2Num.PK3
