/- G2Num.PK3.P4 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT4, entry 4 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv4

namespace G2Num.PK3

open G2Num.PairsB

theorem p4 :
    (pairsOkArr G2Num.PilotF5c.ivT4.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT4.iLo) (jLoD G2Num.PilotF5c.ivT4.j0Num G2Num.PilotF5c.ivT4.j0Exp G2Num.PilotF5c.ivT4.hNum G2Num.PilotF5c.ivT4.hExp) (G2Num.PilotF5c.ivT4.j0Exp + G2Num.PilotF5c.ivT4.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT4.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT4.iHi) (jHiD G2Num.PilotF5c.ivT4.j0Num G2Num.PilotF5c.ivT4.j0Exp G2Num.PilotF5c.ivT4.hNum G2Num.PilotF5c.ivT4.hExp) (G2Num.PilotF5c.ivT4.j0Exp + G2Num.PilotF5c.ivT4.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT4.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT4.iMid) (G2Num.PilotF5c.ivT4.j0Num : Int) G2Num.PilotF5c.ivT4.j0Exp) = true := by decide +kernel

#print axioms p4

end G2Num.PK3
