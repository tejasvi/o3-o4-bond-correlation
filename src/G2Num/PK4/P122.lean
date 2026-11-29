/- G2Num.PK4.P122 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv122, entry 122 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv122

namespace G2Num.PK4

open G2Num.PairsB

theorem p122 :
    (pairsOkArr G2Num.PilotF5c.iv122.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv122.iLo) (jLoD G2Num.PilotF5c.iv122.j0Num G2Num.PilotF5c.iv122.j0Exp G2Num.PilotF5c.iv122.hNum G2Num.PilotF5c.iv122.hExp) (G2Num.PilotF5c.iv122.j0Exp + G2Num.PilotF5c.iv122.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv122.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv122.iHi) (jHiD G2Num.PilotF5c.iv122.j0Num G2Num.PilotF5c.iv122.j0Exp G2Num.PilotF5c.iv122.hNum G2Num.PilotF5c.iv122.hExp) (G2Num.PilotF5c.iv122.j0Exp + G2Num.PilotF5c.iv122.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv122.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv122.iMid) (G2Num.PilotF5c.iv122.j0Num : Int) G2Num.PilotF5c.iv122.j0Exp) = true := by decide +kernel

#print axioms p122

end G2Num.PK4
