/- G2Num.PK3.P83 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT83, entry 83 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv83

namespace G2Num.PK3

open G2Num.PairsB

theorem p83 :
    (pairsOkArr G2Num.PilotF5c.ivT83.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT83.iLo) (jLoD G2Num.PilotF5c.ivT83.j0Num G2Num.PilotF5c.ivT83.j0Exp G2Num.PilotF5c.ivT83.hNum G2Num.PilotF5c.ivT83.hExp) (G2Num.PilotF5c.ivT83.j0Exp + G2Num.PilotF5c.ivT83.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT83.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT83.iHi) (jHiD G2Num.PilotF5c.ivT83.j0Num G2Num.PilotF5c.ivT83.j0Exp G2Num.PilotF5c.ivT83.hNum G2Num.PilotF5c.ivT83.hExp) (G2Num.PilotF5c.ivT83.j0Exp + G2Num.PilotF5c.ivT83.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT83.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT83.iMid) (G2Num.PilotF5c.ivT83.j0Num : Int) G2Num.PilotF5c.ivT83.j0Exp) = true := by decide +kernel

#print axioms p83

end G2Num.PK3
