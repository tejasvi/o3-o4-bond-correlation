/- G2Num.PK3.P60 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT60, entry 60 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv60

namespace G2Num.PK3

open G2Num.PairsB

theorem p60 :
    (pairsOkArr G2Num.PilotF5c.ivT60.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT60.iLo) (jLoD G2Num.PilotF5c.ivT60.j0Num G2Num.PilotF5c.ivT60.j0Exp G2Num.PilotF5c.ivT60.hNum G2Num.PilotF5c.ivT60.hExp) (G2Num.PilotF5c.ivT60.j0Exp + G2Num.PilotF5c.ivT60.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT60.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT60.iHi) (jHiD G2Num.PilotF5c.ivT60.j0Num G2Num.PilotF5c.ivT60.j0Exp G2Num.PilotF5c.ivT60.hNum G2Num.PilotF5c.ivT60.hExp) (G2Num.PilotF5c.ivT60.j0Exp + G2Num.PilotF5c.ivT60.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT60.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT60.iMid) (G2Num.PilotF5c.ivT60.j0Num : Int) G2Num.PilotF5c.ivT60.j0Exp) = true := by decide +kernel

#print axioms p60

end G2Num.PK3
