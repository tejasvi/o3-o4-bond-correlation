/- G2Num.PK3.P152 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT152, entry 152 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv152

namespace G2Num.PK3

open G2Num.PairsB

theorem p152 :
    (pairsOkArr G2Num.PilotF5c.ivT152.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT152.iLo) (jLoD G2Num.PilotF5c.ivT152.j0Num G2Num.PilotF5c.ivT152.j0Exp G2Num.PilotF5c.ivT152.hNum G2Num.PilotF5c.ivT152.hExp) (G2Num.PilotF5c.ivT152.j0Exp + G2Num.PilotF5c.ivT152.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT152.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT152.iHi) (jHiD G2Num.PilotF5c.ivT152.j0Num G2Num.PilotF5c.ivT152.j0Exp G2Num.PilotF5c.ivT152.hNum G2Num.PilotF5c.ivT152.hExp) (G2Num.PilotF5c.ivT152.j0Exp + G2Num.PilotF5c.ivT152.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT152.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT152.iMid) (G2Num.PilotF5c.ivT152.j0Num : Int) G2Num.PilotF5c.ivT152.j0Exp) = true := by decide +kernel

#print axioms p152

end G2Num.PK3
