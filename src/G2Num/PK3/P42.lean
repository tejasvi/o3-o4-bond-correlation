/- G2Num.PK3.P42 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT42, entry 42 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv42

namespace G2Num.PK3

open G2Num.PairsB

theorem p42 :
    (pairsOkArr G2Num.PilotF5c.ivT42.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT42.iLo) (jLoD G2Num.PilotF5c.ivT42.j0Num G2Num.PilotF5c.ivT42.j0Exp G2Num.PilotF5c.ivT42.hNum G2Num.PilotF5c.ivT42.hExp) (G2Num.PilotF5c.ivT42.j0Exp + G2Num.PilotF5c.ivT42.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT42.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT42.iHi) (jHiD G2Num.PilotF5c.ivT42.j0Num G2Num.PilotF5c.ivT42.j0Exp G2Num.PilotF5c.ivT42.hNum G2Num.PilotF5c.ivT42.hExp) (G2Num.PilotF5c.ivT42.j0Exp + G2Num.PilotF5c.ivT42.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT42.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT42.iMid) (G2Num.PilotF5c.ivT42.j0Num : Int) G2Num.PilotF5c.ivT42.j0Exp) = true := by decide +kernel

#print axioms p42

end G2Num.PK3
