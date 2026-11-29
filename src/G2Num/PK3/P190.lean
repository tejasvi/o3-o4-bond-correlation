/- G2Num.PK3.P190 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT190, entry 190 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv190

namespace G2Num.PK3

open G2Num.PairsB

theorem p190 :
    (pairsOkArr G2Num.PilotF5c.ivT190.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT190.iLo) (jLoD G2Num.PilotF5c.ivT190.j0Num G2Num.PilotF5c.ivT190.j0Exp G2Num.PilotF5c.ivT190.hNum G2Num.PilotF5c.ivT190.hExp) (G2Num.PilotF5c.ivT190.j0Exp + G2Num.PilotF5c.ivT190.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT190.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT190.iHi) (jHiD G2Num.PilotF5c.ivT190.j0Num G2Num.PilotF5c.ivT190.j0Exp G2Num.PilotF5c.ivT190.hNum G2Num.PilotF5c.ivT190.hExp) (G2Num.PilotF5c.ivT190.j0Exp + G2Num.PilotF5c.ivT190.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT190.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT190.iMid) (G2Num.PilotF5c.ivT190.j0Num : Int) G2Num.PilotF5c.ivT190.j0Exp) = true := by decide +kernel

#print axioms p190

end G2Num.PK3
