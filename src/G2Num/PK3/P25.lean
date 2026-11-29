/- G2Num.PK3.P25 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT25, entry 25 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv25

namespace G2Num.PK3

open G2Num.PairsB

theorem p25 :
    (pairsOkArr G2Num.PilotF5c.ivT25.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT25.iLo) (jLoD G2Num.PilotF5c.ivT25.j0Num G2Num.PilotF5c.ivT25.j0Exp G2Num.PilotF5c.ivT25.hNum G2Num.PilotF5c.ivT25.hExp) (G2Num.PilotF5c.ivT25.j0Exp + G2Num.PilotF5c.ivT25.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT25.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT25.iHi) (jHiD G2Num.PilotF5c.ivT25.j0Num G2Num.PilotF5c.ivT25.j0Exp G2Num.PilotF5c.ivT25.hNum G2Num.PilotF5c.ivT25.hExp) (G2Num.PilotF5c.ivT25.j0Exp + G2Num.PilotF5c.ivT25.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT25.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT25.iMid) (G2Num.PilotF5c.ivT25.j0Num : Int) G2Num.PilotF5c.ivT25.j0Exp) = true := by decide +kernel

#print axioms p25

end G2Num.PK3
