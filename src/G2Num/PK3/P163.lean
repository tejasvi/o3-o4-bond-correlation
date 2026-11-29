/- G2Num.PK3.P163 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT163, entry 163 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv163

namespace G2Num.PK3

open G2Num.PairsB

theorem p163 :
    (pairsOkArr G2Num.PilotF5c.ivT163.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT163.iLo) (jLoD G2Num.PilotF5c.ivT163.j0Num G2Num.PilotF5c.ivT163.j0Exp G2Num.PilotF5c.ivT163.hNum G2Num.PilotF5c.ivT163.hExp) (G2Num.PilotF5c.ivT163.j0Exp + G2Num.PilotF5c.ivT163.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT163.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT163.iHi) (jHiD G2Num.PilotF5c.ivT163.j0Num G2Num.PilotF5c.ivT163.j0Exp G2Num.PilotF5c.ivT163.hNum G2Num.PilotF5c.ivT163.hExp) (G2Num.PilotF5c.ivT163.j0Exp + G2Num.PilotF5c.ivT163.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT163.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT163.iMid) (G2Num.PilotF5c.ivT163.j0Num : Int) G2Num.PilotF5c.ivT163.j0Exp) = true := by decide +kernel

#print axioms p163

end G2Num.PK3
