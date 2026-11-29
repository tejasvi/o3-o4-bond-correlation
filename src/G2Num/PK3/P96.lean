/- G2Num.PK3.P96 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT96, entry 96 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv96

namespace G2Num.PK3

open G2Num.PairsB

theorem p96 :
    (pairsOkArr G2Num.PilotF5c.ivT96.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT96.iLo) (jLoD G2Num.PilotF5c.ivT96.j0Num G2Num.PilotF5c.ivT96.j0Exp G2Num.PilotF5c.ivT96.hNum G2Num.PilotF5c.ivT96.hExp) (G2Num.PilotF5c.ivT96.j0Exp + G2Num.PilotF5c.ivT96.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT96.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT96.iHi) (jHiD G2Num.PilotF5c.ivT96.j0Num G2Num.PilotF5c.ivT96.j0Exp G2Num.PilotF5c.ivT96.hNum G2Num.PilotF5c.ivT96.hExp) (G2Num.PilotF5c.ivT96.j0Exp + G2Num.PilotF5c.ivT96.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT96.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT96.iMid) (G2Num.PilotF5c.ivT96.j0Num : Int) G2Num.PilotF5c.ivT96.j0Exp) = true := by decide +kernel

#print axioms p96

end G2Num.PK3
