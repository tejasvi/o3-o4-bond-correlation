/- G2Num.PK4.P162 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv162, entry 162 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv162

namespace G2Num.PK4

open G2Num.PairsB

theorem p162 :
    (pairsOkArr G2Num.PilotF5c.iv162.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv162.iLo) (jLoD G2Num.PilotF5c.iv162.j0Num G2Num.PilotF5c.iv162.j0Exp G2Num.PilotF5c.iv162.hNum G2Num.PilotF5c.iv162.hExp) (G2Num.PilotF5c.iv162.j0Exp + G2Num.PilotF5c.iv162.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv162.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv162.iHi) (jHiD G2Num.PilotF5c.iv162.j0Num G2Num.PilotF5c.iv162.j0Exp G2Num.PilotF5c.iv162.hNum G2Num.PilotF5c.iv162.hExp) (G2Num.PilotF5c.iv162.j0Exp + G2Num.PilotF5c.iv162.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv162.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv162.iMid) (G2Num.PilotF5c.iv162.j0Num : Int) G2Num.PilotF5c.iv162.j0Exp) = true := by decide +kernel

#print axioms p162

end G2Num.PK4
