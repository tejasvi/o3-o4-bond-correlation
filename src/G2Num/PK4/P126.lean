/- G2Num.PK4.P126 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv126, entry 126 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv126

namespace G2Num.PK4

open G2Num.PairsB

theorem p126 :
    (pairsOkArr G2Num.PilotF5c.iv126.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv126.iLo) (jLoD G2Num.PilotF5c.iv126.j0Num G2Num.PilotF5c.iv126.j0Exp G2Num.PilotF5c.iv126.hNum G2Num.PilotF5c.iv126.hExp) (G2Num.PilotF5c.iv126.j0Exp + G2Num.PilotF5c.iv126.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv126.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv126.iHi) (jHiD G2Num.PilotF5c.iv126.j0Num G2Num.PilotF5c.iv126.j0Exp G2Num.PilotF5c.iv126.hNum G2Num.PilotF5c.iv126.hExp) (G2Num.PilotF5c.iv126.j0Exp + G2Num.PilotF5c.iv126.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv126.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv126.iMid) (G2Num.PilotF5c.iv126.j0Num : Int) G2Num.PilotF5c.iv126.j0Exp) = true := by decide +kernel

#print axioms p126

end G2Num.PK4
