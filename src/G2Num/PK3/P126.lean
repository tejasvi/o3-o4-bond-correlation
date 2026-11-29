/- G2Num.PK3.P126 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT126, entry 126 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv126

namespace G2Num.PK3

open G2Num.PairsB

theorem p126 :
    (pairsOkArr G2Num.PilotF5c.ivT126.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT126.iLo) (jLoD G2Num.PilotF5c.ivT126.j0Num G2Num.PilotF5c.ivT126.j0Exp G2Num.PilotF5c.ivT126.hNum G2Num.PilotF5c.ivT126.hExp) (G2Num.PilotF5c.ivT126.j0Exp + G2Num.PilotF5c.ivT126.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT126.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT126.iHi) (jHiD G2Num.PilotF5c.ivT126.j0Num G2Num.PilotF5c.ivT126.j0Exp G2Num.PilotF5c.ivT126.hNum G2Num.PilotF5c.ivT126.hExp) (G2Num.PilotF5c.ivT126.j0Exp + G2Num.PilotF5c.ivT126.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT126.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT126.iMid) (G2Num.PilotF5c.ivT126.j0Num : Int) G2Num.PilotF5c.ivT126.j0Exp) = true := by decide +kernel

#print axioms p126

end G2Num.PK3
