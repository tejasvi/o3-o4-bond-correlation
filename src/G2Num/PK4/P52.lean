/- G2Num.PK4.P52 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv52, entry 52 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv52

namespace G2Num.PK4

open G2Num.PairsB

theorem p52 :
    (pairsOkArr G2Num.PilotF5c.iv52.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv52.iLo) (jLoD G2Num.PilotF5c.iv52.j0Num G2Num.PilotF5c.iv52.j0Exp G2Num.PilotF5c.iv52.hNum G2Num.PilotF5c.iv52.hExp) (G2Num.PilotF5c.iv52.j0Exp + G2Num.PilotF5c.iv52.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv52.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv52.iHi) (jHiD G2Num.PilotF5c.iv52.j0Num G2Num.PilotF5c.iv52.j0Exp G2Num.PilotF5c.iv52.hNum G2Num.PilotF5c.iv52.hExp) (G2Num.PilotF5c.iv52.j0Exp + G2Num.PilotF5c.iv52.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv52.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv52.iMid) (G2Num.PilotF5c.iv52.j0Num : Int) G2Num.PilotF5c.iv52.j0Exp) = true := by decide +kernel

#print axioms p52

end G2Num.PK4
