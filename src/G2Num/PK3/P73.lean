/- G2Num.PK3.P73 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT73, entry 73 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv73

namespace G2Num.PK3

open G2Num.PairsB

theorem p73 :
    (pairsOkArr G2Num.PilotF5c.ivT73.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT73.iLo) (jLoD G2Num.PilotF5c.ivT73.j0Num G2Num.PilotF5c.ivT73.j0Exp G2Num.PilotF5c.ivT73.hNum G2Num.PilotF5c.ivT73.hExp) (G2Num.PilotF5c.ivT73.j0Exp + G2Num.PilotF5c.ivT73.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT73.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT73.iHi) (jHiD G2Num.PilotF5c.ivT73.j0Num G2Num.PilotF5c.ivT73.j0Exp G2Num.PilotF5c.ivT73.hNum G2Num.PilotF5c.ivT73.hExp) (G2Num.PilotF5c.ivT73.j0Exp + G2Num.PilotF5c.ivT73.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT73.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT73.iMid) (G2Num.PilotF5c.ivT73.j0Num : Int) G2Num.PilotF5c.ivT73.j0Exp) = true := by decide +kernel

#print axioms p73

end G2Num.PK3
