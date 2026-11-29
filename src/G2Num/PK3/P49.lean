/- G2Num.PK3.P49 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT49, entry 49 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv49

namespace G2Num.PK3

open G2Num.PairsB

theorem p49 :
    (pairsOkArr G2Num.PilotF5c.ivT49.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT49.iLo) (jLoD G2Num.PilotF5c.ivT49.j0Num G2Num.PilotF5c.ivT49.j0Exp G2Num.PilotF5c.ivT49.hNum G2Num.PilotF5c.ivT49.hExp) (G2Num.PilotF5c.ivT49.j0Exp + G2Num.PilotF5c.ivT49.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT49.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT49.iHi) (jHiD G2Num.PilotF5c.ivT49.j0Num G2Num.PilotF5c.ivT49.j0Exp G2Num.PilotF5c.ivT49.hNum G2Num.PilotF5c.ivT49.hExp) (G2Num.PilotF5c.ivT49.j0Exp + G2Num.PilotF5c.ivT49.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT49.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT49.iMid) (G2Num.PilotF5c.ivT49.j0Num : Int) G2Num.PilotF5c.ivT49.j0Exp) = true := by decide +kernel

#print axioms p49

end G2Num.PK3
