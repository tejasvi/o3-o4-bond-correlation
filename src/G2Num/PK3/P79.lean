/- G2Num.PK3.P79 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT79, entry 79 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv79

namespace G2Num.PK3

open G2Num.PairsB

theorem p79 :
    (pairsOkArr G2Num.PilotF5c.ivT79.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT79.iLo) (jLoD G2Num.PilotF5c.ivT79.j0Num G2Num.PilotF5c.ivT79.j0Exp G2Num.PilotF5c.ivT79.hNum G2Num.PilotF5c.ivT79.hExp) (G2Num.PilotF5c.ivT79.j0Exp + G2Num.PilotF5c.ivT79.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT79.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT79.iHi) (jHiD G2Num.PilotF5c.ivT79.j0Num G2Num.PilotF5c.ivT79.j0Exp G2Num.PilotF5c.ivT79.hNum G2Num.PilotF5c.ivT79.hExp) (G2Num.PilotF5c.ivT79.j0Exp + G2Num.PilotF5c.ivT79.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT79.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT79.iMid) (G2Num.PilotF5c.ivT79.j0Num : Int) G2Num.PilotF5c.ivT79.j0Exp) = true := by decide +kernel

#print axioms p79

end G2Num.PK3
