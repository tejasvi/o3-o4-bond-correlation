/- G2Num.PK3.P170 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT170, entry 170 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv170

namespace G2Num.PK3

open G2Num.PairsB

theorem p170 :
    (pairsOkArr G2Num.PilotF5c.ivT170.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT170.iLo) (jLoD G2Num.PilotF5c.ivT170.j0Num G2Num.PilotF5c.ivT170.j0Exp G2Num.PilotF5c.ivT170.hNum G2Num.PilotF5c.ivT170.hExp) (G2Num.PilotF5c.ivT170.j0Exp + G2Num.PilotF5c.ivT170.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT170.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT170.iHi) (jHiD G2Num.PilotF5c.ivT170.j0Num G2Num.PilotF5c.ivT170.j0Exp G2Num.PilotF5c.ivT170.hNum G2Num.PilotF5c.ivT170.hExp) (G2Num.PilotF5c.ivT170.j0Exp + G2Num.PilotF5c.ivT170.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT170.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT170.iMid) (G2Num.PilotF5c.ivT170.j0Num : Int) G2Num.PilotF5c.ivT170.j0Exp) = true := by decide +kernel

#print axioms p170

end G2Num.PK3
