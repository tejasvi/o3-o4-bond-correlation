/- G2Num.PK3.P54 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT54, entry 54 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv54

namespace G2Num.PK3

open G2Num.PairsB

theorem p54 :
    (pairsOkArr G2Num.PilotF5c.ivT54.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT54.iLo) (jLoD G2Num.PilotF5c.ivT54.j0Num G2Num.PilotF5c.ivT54.j0Exp G2Num.PilotF5c.ivT54.hNum G2Num.PilotF5c.ivT54.hExp) (G2Num.PilotF5c.ivT54.j0Exp + G2Num.PilotF5c.ivT54.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT54.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT54.iHi) (jHiD G2Num.PilotF5c.ivT54.j0Num G2Num.PilotF5c.ivT54.j0Exp G2Num.PilotF5c.ivT54.hNum G2Num.PilotF5c.ivT54.hExp) (G2Num.PilotF5c.ivT54.j0Exp + G2Num.PilotF5c.ivT54.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT54.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT54.iMid) (G2Num.PilotF5c.ivT54.j0Num : Int) G2Num.PilotF5c.ivT54.j0Exp) = true := by decide +kernel

#print axioms p54

end G2Num.PK3
