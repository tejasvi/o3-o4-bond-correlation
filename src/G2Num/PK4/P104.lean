/- G2Num.PK4.P104 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv104, entry 104 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv104

namespace G2Num.PK4

open G2Num.PairsB

theorem p104 :
    (pairsOkArr G2Num.PilotF5c.iv104.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv104.iLo) (jLoD G2Num.PilotF5c.iv104.j0Num G2Num.PilotF5c.iv104.j0Exp G2Num.PilotF5c.iv104.hNum G2Num.PilotF5c.iv104.hExp) (G2Num.PilotF5c.iv104.j0Exp + G2Num.PilotF5c.iv104.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv104.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv104.iHi) (jHiD G2Num.PilotF5c.iv104.j0Num G2Num.PilotF5c.iv104.j0Exp G2Num.PilotF5c.iv104.hNum G2Num.PilotF5c.iv104.hExp) (G2Num.PilotF5c.iv104.j0Exp + G2Num.PilotF5c.iv104.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv104.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv104.iMid) (G2Num.PilotF5c.iv104.j0Num : Int) G2Num.PilotF5c.iv104.j0Exp) = true := by decide +kernel

#print axioms p104

end G2Num.PK4
