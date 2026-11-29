/- G2Num.PK4.P168 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv168, entry 168 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv168

namespace G2Num.PK4

open G2Num.PairsB

theorem p168 :
    (pairsOkArr G2Num.PilotF5c.iv168.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv168.iLo) (jLoD G2Num.PilotF5c.iv168.j0Num G2Num.PilotF5c.iv168.j0Exp G2Num.PilotF5c.iv168.hNum G2Num.PilotF5c.iv168.hExp) (G2Num.PilotF5c.iv168.j0Exp + G2Num.PilotF5c.iv168.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv168.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv168.iHi) (jHiD G2Num.PilotF5c.iv168.j0Num G2Num.PilotF5c.iv168.j0Exp G2Num.PilotF5c.iv168.hNum G2Num.PilotF5c.iv168.hExp) (G2Num.PilotF5c.iv168.j0Exp + G2Num.PilotF5c.iv168.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv168.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv168.iMid) (G2Num.PilotF5c.iv168.j0Num : Int) G2Num.PilotF5c.iv168.j0Exp) = true := by decide +kernel

#print axioms p168

end G2Num.PK4
