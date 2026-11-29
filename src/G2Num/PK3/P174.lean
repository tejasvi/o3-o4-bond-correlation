/- G2Num.PK3.P174 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT174, entry 174 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv174

namespace G2Num.PK3

open G2Num.PairsB

theorem p174 :
    (pairsOkArr G2Num.PilotF5c.ivT174.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT174.iLo) (jLoD G2Num.PilotF5c.ivT174.j0Num G2Num.PilotF5c.ivT174.j0Exp G2Num.PilotF5c.ivT174.hNum G2Num.PilotF5c.ivT174.hExp) (G2Num.PilotF5c.ivT174.j0Exp + G2Num.PilotF5c.ivT174.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT174.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT174.iHi) (jHiD G2Num.PilotF5c.ivT174.j0Num G2Num.PilotF5c.ivT174.j0Exp G2Num.PilotF5c.ivT174.hNum G2Num.PilotF5c.ivT174.hExp) (G2Num.PilotF5c.ivT174.j0Exp + G2Num.PilotF5c.ivT174.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT174.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT174.iMid) (G2Num.PilotF5c.ivT174.j0Num : Int) G2Num.PilotF5c.ivT174.j0Exp) = true := by decide +kernel

#print axioms p174

end G2Num.PK3
