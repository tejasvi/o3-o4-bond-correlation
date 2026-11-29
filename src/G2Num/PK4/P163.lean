/- G2Num.PK4.P163 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv163, entry 163 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv163

namespace G2Num.PK4

open G2Num.PairsB

theorem p163 :
    (pairsOkArr G2Num.PilotF5c.iv163.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv163.iLo) (jLoD G2Num.PilotF5c.iv163.j0Num G2Num.PilotF5c.iv163.j0Exp G2Num.PilotF5c.iv163.hNum G2Num.PilotF5c.iv163.hExp) (G2Num.PilotF5c.iv163.j0Exp + G2Num.PilotF5c.iv163.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv163.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv163.iHi) (jHiD G2Num.PilotF5c.iv163.j0Num G2Num.PilotF5c.iv163.j0Exp G2Num.PilotF5c.iv163.hNum G2Num.PilotF5c.iv163.hExp) (G2Num.PilotF5c.iv163.j0Exp + G2Num.PilotF5c.iv163.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv163.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv163.iMid) (G2Num.PilotF5c.iv163.j0Num : Int) G2Num.PilotF5c.iv163.j0Exp) = true := by decide +kernel

#print axioms p163

end G2Num.PK4
