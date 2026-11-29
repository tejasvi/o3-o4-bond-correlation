/- G2Num.PK3.P112 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT112, entry 112 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv112

namespace G2Num.PK3

open G2Num.PairsB

theorem p112 :
    (pairsOkArr G2Num.PilotF5c.ivT112.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT112.iLo) (jLoD G2Num.PilotF5c.ivT112.j0Num G2Num.PilotF5c.ivT112.j0Exp G2Num.PilotF5c.ivT112.hNum G2Num.PilotF5c.ivT112.hExp) (G2Num.PilotF5c.ivT112.j0Exp + G2Num.PilotF5c.ivT112.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT112.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT112.iHi) (jHiD G2Num.PilotF5c.ivT112.j0Num G2Num.PilotF5c.ivT112.j0Exp G2Num.PilotF5c.ivT112.hNum G2Num.PilotF5c.ivT112.hExp) (G2Num.PilotF5c.ivT112.j0Exp + G2Num.PilotF5c.ivT112.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT112.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT112.iMid) (G2Num.PilotF5c.ivT112.j0Num : Int) G2Num.PilotF5c.ivT112.j0Exp) = true := by decide +kernel

#print axioms p112

end G2Num.PK3
