/- G2Num.PK3.P74 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT74, entry 74 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv74

namespace G2Num.PK3

open G2Num.PairsB

theorem p74 :
    (pairsOkArr G2Num.PilotF5c.ivT74.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT74.iLo) (jLoD G2Num.PilotF5c.ivT74.j0Num G2Num.PilotF5c.ivT74.j0Exp G2Num.PilotF5c.ivT74.hNum G2Num.PilotF5c.ivT74.hExp) (G2Num.PilotF5c.ivT74.j0Exp + G2Num.PilotF5c.ivT74.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT74.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT74.iHi) (jHiD G2Num.PilotF5c.ivT74.j0Num G2Num.PilotF5c.ivT74.j0Exp G2Num.PilotF5c.ivT74.hNum G2Num.PilotF5c.ivT74.hExp) (G2Num.PilotF5c.ivT74.j0Exp + G2Num.PilotF5c.ivT74.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT74.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT74.iMid) (G2Num.PilotF5c.ivT74.j0Num : Int) G2Num.PilotF5c.ivT74.j0Exp) = true := by decide +kernel

#print axioms p74

end G2Num.PK3
