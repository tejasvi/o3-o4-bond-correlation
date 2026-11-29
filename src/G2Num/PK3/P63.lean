/- G2Num.PK3.P63 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT63, entry 63 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv63

namespace G2Num.PK3

open G2Num.PairsB

theorem p63 :
    (pairsOkArr G2Num.PilotF5c.ivT63.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT63.iLo) (jLoD G2Num.PilotF5c.ivT63.j0Num G2Num.PilotF5c.ivT63.j0Exp G2Num.PilotF5c.ivT63.hNum G2Num.PilotF5c.ivT63.hExp) (G2Num.PilotF5c.ivT63.j0Exp + G2Num.PilotF5c.ivT63.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT63.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT63.iHi) (jHiD G2Num.PilotF5c.ivT63.j0Num G2Num.PilotF5c.ivT63.j0Exp G2Num.PilotF5c.ivT63.hNum G2Num.PilotF5c.ivT63.hExp) (G2Num.PilotF5c.ivT63.j0Exp + G2Num.PilotF5c.ivT63.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT63.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT63.iMid) (G2Num.PilotF5c.ivT63.j0Num : Int) G2Num.PilotF5c.ivT63.j0Exp) = true := by decide +kernel

#print axioms p63

end G2Num.PK3
