/- G2Num.PK3.P70 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT70, entry 70 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv70

namespace G2Num.PK3

open G2Num.PairsB

theorem p70 :
    (pairsOkArr G2Num.PilotF5c.ivT70.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT70.iLo) (jLoD G2Num.PilotF5c.ivT70.j0Num G2Num.PilotF5c.ivT70.j0Exp G2Num.PilotF5c.ivT70.hNum G2Num.PilotF5c.ivT70.hExp) (G2Num.PilotF5c.ivT70.j0Exp + G2Num.PilotF5c.ivT70.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT70.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT70.iHi) (jHiD G2Num.PilotF5c.ivT70.j0Num G2Num.PilotF5c.ivT70.j0Exp G2Num.PilotF5c.ivT70.hNum G2Num.PilotF5c.ivT70.hExp) (G2Num.PilotF5c.ivT70.j0Exp + G2Num.PilotF5c.ivT70.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT70.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT70.iMid) (G2Num.PilotF5c.ivT70.j0Num : Int) G2Num.PilotF5c.ivT70.j0Exp) = true := by decide +kernel

#print axioms p70

end G2Num.PK3
