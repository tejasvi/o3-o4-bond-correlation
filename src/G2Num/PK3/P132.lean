/- G2Num.PK3.P132 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT132, entry 132 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv132

namespace G2Num.PK3

open G2Num.PairsB

theorem p132 :
    (pairsOkArr G2Num.PilotF5c.ivT132.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT132.iLo) (jLoD G2Num.PilotF5c.ivT132.j0Num G2Num.PilotF5c.ivT132.j0Exp G2Num.PilotF5c.ivT132.hNum G2Num.PilotF5c.ivT132.hExp) (G2Num.PilotF5c.ivT132.j0Exp + G2Num.PilotF5c.ivT132.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT132.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT132.iHi) (jHiD G2Num.PilotF5c.ivT132.j0Num G2Num.PilotF5c.ivT132.j0Exp G2Num.PilotF5c.ivT132.hNum G2Num.PilotF5c.ivT132.hExp) (G2Num.PilotF5c.ivT132.j0Exp + G2Num.PilotF5c.ivT132.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT132.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT132.iMid) (G2Num.PilotF5c.ivT132.j0Num : Int) G2Num.PilotF5c.ivT132.j0Exp) = true := by decide +kernel

#print axioms p132

end G2Num.PK3
