/- G2Num.PK3.P119 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT119, entry 119 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv119

namespace G2Num.PK3

open G2Num.PairsB

theorem p119 :
    (pairsOkArr G2Num.PilotF5c.ivT119.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT119.iLo) (jLoD G2Num.PilotF5c.ivT119.j0Num G2Num.PilotF5c.ivT119.j0Exp G2Num.PilotF5c.ivT119.hNum G2Num.PilotF5c.ivT119.hExp) (G2Num.PilotF5c.ivT119.j0Exp + G2Num.PilotF5c.ivT119.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT119.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT119.iHi) (jHiD G2Num.PilotF5c.ivT119.j0Num G2Num.PilotF5c.ivT119.j0Exp G2Num.PilotF5c.ivT119.hNum G2Num.PilotF5c.ivT119.hExp) (G2Num.PilotF5c.ivT119.j0Exp + G2Num.PilotF5c.ivT119.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT119.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT119.iMid) (G2Num.PilotF5c.ivT119.j0Num : Int) G2Num.PilotF5c.ivT119.j0Exp) = true := by decide +kernel

#print axioms p119

end G2Num.PK3
