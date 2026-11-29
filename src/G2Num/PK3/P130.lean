/- G2Num.PK3.P130 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT130, entry 130 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv130

namespace G2Num.PK3

open G2Num.PairsB

theorem p130 :
    (pairsOkArr G2Num.PilotF5c.ivT130.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT130.iLo) (jLoD G2Num.PilotF5c.ivT130.j0Num G2Num.PilotF5c.ivT130.j0Exp G2Num.PilotF5c.ivT130.hNum G2Num.PilotF5c.ivT130.hExp) (G2Num.PilotF5c.ivT130.j0Exp + G2Num.PilotF5c.ivT130.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT130.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT130.iHi) (jHiD G2Num.PilotF5c.ivT130.j0Num G2Num.PilotF5c.ivT130.j0Exp G2Num.PilotF5c.ivT130.hNum G2Num.PilotF5c.ivT130.hExp) (G2Num.PilotF5c.ivT130.j0Exp + G2Num.PilotF5c.ivT130.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT130.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT130.iMid) (G2Num.PilotF5c.ivT130.j0Num : Int) G2Num.PilotF5c.ivT130.j0Exp) = true := by decide +kernel

#print axioms p130

end G2Num.PK3
