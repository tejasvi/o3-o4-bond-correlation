/- G2Num.PK3.P118 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT118, entry 118 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv118

namespace G2Num.PK3

open G2Num.PairsB

theorem p118 :
    (pairsOkArr G2Num.PilotF5c.ivT118.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT118.iLo) (jLoD G2Num.PilotF5c.ivT118.j0Num G2Num.PilotF5c.ivT118.j0Exp G2Num.PilotF5c.ivT118.hNum G2Num.PilotF5c.ivT118.hExp) (G2Num.PilotF5c.ivT118.j0Exp + G2Num.PilotF5c.ivT118.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT118.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT118.iHi) (jHiD G2Num.PilotF5c.ivT118.j0Num G2Num.PilotF5c.ivT118.j0Exp G2Num.PilotF5c.ivT118.hNum G2Num.PilotF5c.ivT118.hExp) (G2Num.PilotF5c.ivT118.j0Exp + G2Num.PilotF5c.ivT118.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT118.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT118.iMid) (G2Num.PilotF5c.ivT118.j0Num : Int) G2Num.PilotF5c.ivT118.j0Exp) = true := by decide +kernel

#print axioms p118

end G2Num.PK3
