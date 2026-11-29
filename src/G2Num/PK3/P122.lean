/- G2Num.PK3.P122 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT122, entry 122 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv122

namespace G2Num.PK3

open G2Num.PairsB

theorem p122 :
    (pairsOkArr G2Num.PilotF5c.ivT122.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT122.iLo) (jLoD G2Num.PilotF5c.ivT122.j0Num G2Num.PilotF5c.ivT122.j0Exp G2Num.PilotF5c.ivT122.hNum G2Num.PilotF5c.ivT122.hExp) (G2Num.PilotF5c.ivT122.j0Exp + G2Num.PilotF5c.ivT122.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT122.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT122.iHi) (jHiD G2Num.PilotF5c.ivT122.j0Num G2Num.PilotF5c.ivT122.j0Exp G2Num.PilotF5c.ivT122.hNum G2Num.PilotF5c.ivT122.hExp) (G2Num.PilotF5c.ivT122.j0Exp + G2Num.PilotF5c.ivT122.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT122.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT122.iMid) (G2Num.PilotF5c.ivT122.j0Num : Int) G2Num.PilotF5c.ivT122.j0Exp) = true := by decide +kernel

#print axioms p122

end G2Num.PK3
