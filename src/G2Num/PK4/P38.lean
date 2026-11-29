/- G2Num.PK4.P38 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv38, entry 38 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv38

namespace G2Num.PK4

open G2Num.PairsB

theorem p38 :
    (pairsOkArr G2Num.PilotF5c.iv38.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv38.iLo) (jLoD G2Num.PilotF5c.iv38.j0Num G2Num.PilotF5c.iv38.j0Exp G2Num.PilotF5c.iv38.hNum G2Num.PilotF5c.iv38.hExp) (G2Num.PilotF5c.iv38.j0Exp + G2Num.PilotF5c.iv38.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv38.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv38.iHi) (jHiD G2Num.PilotF5c.iv38.j0Num G2Num.PilotF5c.iv38.j0Exp G2Num.PilotF5c.iv38.hNum G2Num.PilotF5c.iv38.hExp) (G2Num.PilotF5c.iv38.j0Exp + G2Num.PilotF5c.iv38.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv38.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv38.iMid) (G2Num.PilotF5c.iv38.j0Num : Int) G2Num.PilotF5c.iv38.j0Exp) = true := by decide +kernel

#print axioms p38

end G2Num.PK4
