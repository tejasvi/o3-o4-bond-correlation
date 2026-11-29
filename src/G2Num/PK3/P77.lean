/- G2Num.PK3.P77 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT77, entry 77 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv77

namespace G2Num.PK3

open G2Num.PairsB

theorem p77 :
    (pairsOkArr G2Num.PilotF5c.ivT77.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT77.iLo) (jLoD G2Num.PilotF5c.ivT77.j0Num G2Num.PilotF5c.ivT77.j0Exp G2Num.PilotF5c.ivT77.hNum G2Num.PilotF5c.ivT77.hExp) (G2Num.PilotF5c.ivT77.j0Exp + G2Num.PilotF5c.ivT77.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT77.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT77.iHi) (jHiD G2Num.PilotF5c.ivT77.j0Num G2Num.PilotF5c.ivT77.j0Exp G2Num.PilotF5c.ivT77.hNum G2Num.PilotF5c.ivT77.hExp) (G2Num.PilotF5c.ivT77.j0Exp + G2Num.PilotF5c.ivT77.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT77.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT77.iMid) (G2Num.PilotF5c.ivT77.j0Num : Int) G2Num.PilotF5c.ivT77.j0Exp) = true := by decide +kernel

#print axioms p77

end G2Num.PK3
