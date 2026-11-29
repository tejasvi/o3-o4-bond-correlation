/- G2Num.PK3.P97 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT97, entry 97 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv97

namespace G2Num.PK3

open G2Num.PairsB

theorem p97 :
    (pairsOkArr G2Num.PilotF5c.ivT97.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT97.iLo) (jLoD G2Num.PilotF5c.ivT97.j0Num G2Num.PilotF5c.ivT97.j0Exp G2Num.PilotF5c.ivT97.hNum G2Num.PilotF5c.ivT97.hExp) (G2Num.PilotF5c.ivT97.j0Exp + G2Num.PilotF5c.ivT97.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT97.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT97.iHi) (jHiD G2Num.PilotF5c.ivT97.j0Num G2Num.PilotF5c.ivT97.j0Exp G2Num.PilotF5c.ivT97.hNum G2Num.PilotF5c.ivT97.hExp) (G2Num.PilotF5c.ivT97.j0Exp + G2Num.PilotF5c.ivT97.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT97.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT97.iMid) (G2Num.PilotF5c.ivT97.j0Num : Int) G2Num.PilotF5c.ivT97.j0Exp) = true := by decide +kernel

#print axioms p97

end G2Num.PK3
