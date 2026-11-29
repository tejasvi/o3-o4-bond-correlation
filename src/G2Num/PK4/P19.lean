/- G2Num.PK4.P19 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv19, entry 19 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv19

namespace G2Num.PK4

open G2Num.PairsB

theorem p19 :
    (pairsOkArr G2Num.PilotF5c.iv19.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv19.iLo) (jLoD G2Num.PilotF5c.iv19.j0Num G2Num.PilotF5c.iv19.j0Exp G2Num.PilotF5c.iv19.hNum G2Num.PilotF5c.iv19.hExp) (G2Num.PilotF5c.iv19.j0Exp + G2Num.PilotF5c.iv19.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv19.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv19.iHi) (jHiD G2Num.PilotF5c.iv19.j0Num G2Num.PilotF5c.iv19.j0Exp G2Num.PilotF5c.iv19.hNum G2Num.PilotF5c.iv19.hExp) (G2Num.PilotF5c.iv19.j0Exp + G2Num.PilotF5c.iv19.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv19.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv19.iMid) (G2Num.PilotF5c.iv19.j0Num : Int) G2Num.PilotF5c.iv19.j0Exp) = true := by decide +kernel

#print axioms p19

end G2Num.PK4
