/- G2Num.PK3.P128 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT128, entry 128 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv128

namespace G2Num.PK3

open G2Num.PairsB

theorem p128 :
    (pairsOkArr G2Num.PilotF5c.ivT128.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT128.iLo) (jLoD G2Num.PilotF5c.ivT128.j0Num G2Num.PilotF5c.ivT128.j0Exp G2Num.PilotF5c.ivT128.hNum G2Num.PilotF5c.ivT128.hExp) (G2Num.PilotF5c.ivT128.j0Exp + G2Num.PilotF5c.ivT128.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT128.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT128.iHi) (jHiD G2Num.PilotF5c.ivT128.j0Num G2Num.PilotF5c.ivT128.j0Exp G2Num.PilotF5c.ivT128.hNum G2Num.PilotF5c.ivT128.hExp) (G2Num.PilotF5c.ivT128.j0Exp + G2Num.PilotF5c.ivT128.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT128.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT128.iMid) (G2Num.PilotF5c.ivT128.j0Num : Int) G2Num.PilotF5c.ivT128.j0Exp) = true := by decide +kernel

#print axioms p128

end G2Num.PK3
