/- G2Num.PK3.P69 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT69, entry 69 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv69

namespace G2Num.PK3

open G2Num.PairsB

theorem p69 :
    (pairsOkArr G2Num.PilotF5c.ivT69.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT69.iLo) (jLoD G2Num.PilotF5c.ivT69.j0Num G2Num.PilotF5c.ivT69.j0Exp G2Num.PilotF5c.ivT69.hNum G2Num.PilotF5c.ivT69.hExp) (G2Num.PilotF5c.ivT69.j0Exp + G2Num.PilotF5c.ivT69.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT69.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT69.iHi) (jHiD G2Num.PilotF5c.ivT69.j0Num G2Num.PilotF5c.ivT69.j0Exp G2Num.PilotF5c.ivT69.hNum G2Num.PilotF5c.ivT69.hExp) (G2Num.PilotF5c.ivT69.j0Exp + G2Num.PilotF5c.ivT69.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT69.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT69.iMid) (G2Num.PilotF5c.ivT69.j0Num : Int) G2Num.PilotF5c.ivT69.j0Exp) = true := by decide +kernel

#print axioms p69

end G2Num.PK3
