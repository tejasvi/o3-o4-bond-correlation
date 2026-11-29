/- G2Num.PK3.P48 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT48, entry 48 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv48

namespace G2Num.PK3

open G2Num.PairsB

theorem p48 :
    (pairsOkArr G2Num.PilotF5c.ivT48.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT48.iLo) (jLoD G2Num.PilotF5c.ivT48.j0Num G2Num.PilotF5c.ivT48.j0Exp G2Num.PilotF5c.ivT48.hNum G2Num.PilotF5c.ivT48.hExp) (G2Num.PilotF5c.ivT48.j0Exp + G2Num.PilotF5c.ivT48.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT48.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT48.iHi) (jHiD G2Num.PilotF5c.ivT48.j0Num G2Num.PilotF5c.ivT48.j0Exp G2Num.PilotF5c.ivT48.hNum G2Num.PilotF5c.ivT48.hExp) (G2Num.PilotF5c.ivT48.j0Exp + G2Num.PilotF5c.ivT48.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT48.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT48.iMid) (G2Num.PilotF5c.ivT48.j0Num : Int) G2Num.PilotF5c.ivT48.j0Exp) = true := by decide +kernel

#print axioms p48

end G2Num.PK3
