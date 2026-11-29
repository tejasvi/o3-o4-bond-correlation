/- G2Num.PK3.P104 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT104, entry 104 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv104

namespace G2Num.PK3

open G2Num.PairsB

theorem p104 :
    (pairsOkArr G2Num.PilotF5c.ivT104.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT104.iLo) (jLoD G2Num.PilotF5c.ivT104.j0Num G2Num.PilotF5c.ivT104.j0Exp G2Num.PilotF5c.ivT104.hNum G2Num.PilotF5c.ivT104.hExp) (G2Num.PilotF5c.ivT104.j0Exp + G2Num.PilotF5c.ivT104.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT104.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT104.iHi) (jHiD G2Num.PilotF5c.ivT104.j0Num G2Num.PilotF5c.ivT104.j0Exp G2Num.PilotF5c.ivT104.hNum G2Num.PilotF5c.ivT104.hExp) (G2Num.PilotF5c.ivT104.j0Exp + G2Num.PilotF5c.ivT104.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT104.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT104.iMid) (G2Num.PilotF5c.ivT104.j0Num : Int) G2Num.PilotF5c.ivT104.j0Exp) = true := by decide +kernel

#print axioms p104

end G2Num.PK3
