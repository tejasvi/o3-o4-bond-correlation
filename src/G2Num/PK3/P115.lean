/- G2Num.PK3.P115 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT115, entry 115 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv115

namespace G2Num.PK3

open G2Num.PairsB

theorem p115 :
    (pairsOkArr G2Num.PilotF5c.ivT115.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT115.iLo) (jLoD G2Num.PilotF5c.ivT115.j0Num G2Num.PilotF5c.ivT115.j0Exp G2Num.PilotF5c.ivT115.hNum G2Num.PilotF5c.ivT115.hExp) (G2Num.PilotF5c.ivT115.j0Exp + G2Num.PilotF5c.ivT115.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT115.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT115.iHi) (jHiD G2Num.PilotF5c.ivT115.j0Num G2Num.PilotF5c.ivT115.j0Exp G2Num.PilotF5c.ivT115.hNum G2Num.PilotF5c.ivT115.hExp) (G2Num.PilotF5c.ivT115.j0Exp + G2Num.PilotF5c.ivT115.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT115.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT115.iMid) (G2Num.PilotF5c.ivT115.j0Num : Int) G2Num.PilotF5c.ivT115.j0Exp) = true := by decide +kernel

#print axioms p115

end G2Num.PK3
