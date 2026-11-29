/- G2Num.PK3.P149 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT149, entry 149 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv149

namespace G2Num.PK3

open G2Num.PairsB

theorem p149 :
    (pairsOkArr G2Num.PilotF5c.ivT149.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT149.iLo) (jLoD G2Num.PilotF5c.ivT149.j0Num G2Num.PilotF5c.ivT149.j0Exp G2Num.PilotF5c.ivT149.hNum G2Num.PilotF5c.ivT149.hExp) (G2Num.PilotF5c.ivT149.j0Exp + G2Num.PilotF5c.ivT149.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT149.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT149.iHi) (jHiD G2Num.PilotF5c.ivT149.j0Num G2Num.PilotF5c.ivT149.j0Exp G2Num.PilotF5c.ivT149.hNum G2Num.PilotF5c.ivT149.hExp) (G2Num.PilotF5c.ivT149.j0Exp + G2Num.PilotF5c.ivT149.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT149.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT149.iMid) (G2Num.PilotF5c.ivT149.j0Num : Int) G2Num.PilotF5c.ivT149.j0Exp) = true := by decide +kernel

#print axioms p149

end G2Num.PK3
