/- G2Num.PK3.P173 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT173, entry 173 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv173

namespace G2Num.PK3

open G2Num.PairsB

theorem p173 :
    (pairsOkArr G2Num.PilotF5c.ivT173.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT173.iLo) (jLoD G2Num.PilotF5c.ivT173.j0Num G2Num.PilotF5c.ivT173.j0Exp G2Num.PilotF5c.ivT173.hNum G2Num.PilotF5c.ivT173.hExp) (G2Num.PilotF5c.ivT173.j0Exp + G2Num.PilotF5c.ivT173.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT173.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT173.iHi) (jHiD G2Num.PilotF5c.ivT173.j0Num G2Num.PilotF5c.ivT173.j0Exp G2Num.PilotF5c.ivT173.hNum G2Num.PilotF5c.ivT173.hExp) (G2Num.PilotF5c.ivT173.j0Exp + G2Num.PilotF5c.ivT173.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT173.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT173.iMid) (G2Num.PilotF5c.ivT173.j0Num : Int) G2Num.PilotF5c.ivT173.j0Exp) = true := by decide +kernel

#print axioms p173

end G2Num.PK3
