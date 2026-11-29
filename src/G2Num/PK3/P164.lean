/- G2Num.PK3.P164 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT164, entry 164 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv164

namespace G2Num.PK3

open G2Num.PairsB

theorem p164 :
    (pairsOkArr G2Num.PilotF5c.ivT164.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT164.iLo) (jLoD G2Num.PilotF5c.ivT164.j0Num G2Num.PilotF5c.ivT164.j0Exp G2Num.PilotF5c.ivT164.hNum G2Num.PilotF5c.ivT164.hExp) (G2Num.PilotF5c.ivT164.j0Exp + G2Num.PilotF5c.ivT164.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT164.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT164.iHi) (jHiD G2Num.PilotF5c.ivT164.j0Num G2Num.PilotF5c.ivT164.j0Exp G2Num.PilotF5c.ivT164.hNum G2Num.PilotF5c.ivT164.hExp) (G2Num.PilotF5c.ivT164.j0Exp + G2Num.PilotF5c.ivT164.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT164.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT164.iMid) (G2Num.PilotF5c.ivT164.j0Num : Int) G2Num.PilotF5c.ivT164.j0Exp) = true := by decide +kernel

#print axioms p164

end G2Num.PK3
