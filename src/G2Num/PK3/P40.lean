/- G2Num.PK3.P40 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT40, entry 40 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv40

namespace G2Num.PK3

open G2Num.PairsB

theorem p40 :
    (pairsOkArr G2Num.PilotF5c.ivT40.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT40.iLo) (jLoD G2Num.PilotF5c.ivT40.j0Num G2Num.PilotF5c.ivT40.j0Exp G2Num.PilotF5c.ivT40.hNum G2Num.PilotF5c.ivT40.hExp) (G2Num.PilotF5c.ivT40.j0Exp + G2Num.PilotF5c.ivT40.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT40.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT40.iHi) (jHiD G2Num.PilotF5c.ivT40.j0Num G2Num.PilotF5c.ivT40.j0Exp G2Num.PilotF5c.ivT40.hNum G2Num.PilotF5c.ivT40.hExp) (G2Num.PilotF5c.ivT40.j0Exp + G2Num.PilotF5c.ivT40.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT40.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT40.iMid) (G2Num.PilotF5c.ivT40.j0Num : Int) G2Num.PilotF5c.ivT40.j0Exp) = true := by decide +kernel

#print axioms p40

end G2Num.PK3
