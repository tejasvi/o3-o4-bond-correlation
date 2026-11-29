/- G2Num.PK3.P43 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT43, entry 43 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv43

namespace G2Num.PK3

open G2Num.PairsB

theorem p43 :
    (pairsOkArr G2Num.PilotF5c.ivT43.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT43.iLo) (jLoD G2Num.PilotF5c.ivT43.j0Num G2Num.PilotF5c.ivT43.j0Exp G2Num.PilotF5c.ivT43.hNum G2Num.PilotF5c.ivT43.hExp) (G2Num.PilotF5c.ivT43.j0Exp + G2Num.PilotF5c.ivT43.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT43.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT43.iHi) (jHiD G2Num.PilotF5c.ivT43.j0Num G2Num.PilotF5c.ivT43.j0Exp G2Num.PilotF5c.ivT43.hNum G2Num.PilotF5c.ivT43.hExp) (G2Num.PilotF5c.ivT43.j0Exp + G2Num.PilotF5c.ivT43.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT43.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT43.iMid) (G2Num.PilotF5c.ivT43.j0Num : Int) G2Num.PilotF5c.ivT43.j0Exp) = true := by decide +kernel

#print axioms p43

end G2Num.PK3
