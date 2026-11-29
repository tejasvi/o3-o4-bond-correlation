/- G2Num.PK3.P80 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT80, entry 80 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv80

namespace G2Num.PK3

open G2Num.PairsB

theorem p80 :
    (pairsOkArr G2Num.PilotF5c.ivT80.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT80.iLo) (jLoD G2Num.PilotF5c.ivT80.j0Num G2Num.PilotF5c.ivT80.j0Exp G2Num.PilotF5c.ivT80.hNum G2Num.PilotF5c.ivT80.hExp) (G2Num.PilotF5c.ivT80.j0Exp + G2Num.PilotF5c.ivT80.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT80.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT80.iHi) (jHiD G2Num.PilotF5c.ivT80.j0Num G2Num.PilotF5c.ivT80.j0Exp G2Num.PilotF5c.ivT80.hNum G2Num.PilotF5c.ivT80.hExp) (G2Num.PilotF5c.ivT80.j0Exp + G2Num.PilotF5c.ivT80.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT80.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT80.iMid) (G2Num.PilotF5c.ivT80.j0Num : Int) G2Num.PilotF5c.ivT80.j0Exp) = true := by decide +kernel

#print axioms p80

end G2Num.PK3
