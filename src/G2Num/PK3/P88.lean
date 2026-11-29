/- G2Num.PK3.P88 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT88, entry 88 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv88

namespace G2Num.PK3

open G2Num.PairsB

theorem p88 :
    (pairsOkArr G2Num.PilotF5c.ivT88.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT88.iLo) (jLoD G2Num.PilotF5c.ivT88.j0Num G2Num.PilotF5c.ivT88.j0Exp G2Num.PilotF5c.ivT88.hNum G2Num.PilotF5c.ivT88.hExp) (G2Num.PilotF5c.ivT88.j0Exp + G2Num.PilotF5c.ivT88.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT88.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT88.iHi) (jHiD G2Num.PilotF5c.ivT88.j0Num G2Num.PilotF5c.ivT88.j0Exp G2Num.PilotF5c.ivT88.hNum G2Num.PilotF5c.ivT88.hExp) (G2Num.PilotF5c.ivT88.j0Exp + G2Num.PilotF5c.ivT88.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT88.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT88.iMid) (G2Num.PilotF5c.ivT88.j0Num : Int) G2Num.PilotF5c.ivT88.j0Exp) = true := by decide +kernel

#print axioms p88

end G2Num.PK3
