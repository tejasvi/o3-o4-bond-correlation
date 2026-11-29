/- G2Num.PK3.P72 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT72, entry 72 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv72

namespace G2Num.PK3

open G2Num.PairsB

theorem p72 :
    (pairsOkArr G2Num.PilotF5c.ivT72.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT72.iLo) (jLoD G2Num.PilotF5c.ivT72.j0Num G2Num.PilotF5c.ivT72.j0Exp G2Num.PilotF5c.ivT72.hNum G2Num.PilotF5c.ivT72.hExp) (G2Num.PilotF5c.ivT72.j0Exp + G2Num.PilotF5c.ivT72.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT72.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT72.iHi) (jHiD G2Num.PilotF5c.ivT72.j0Num G2Num.PilotF5c.ivT72.j0Exp G2Num.PilotF5c.ivT72.hNum G2Num.PilotF5c.ivT72.hExp) (G2Num.PilotF5c.ivT72.j0Exp + G2Num.PilotF5c.ivT72.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT72.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT72.iMid) (G2Num.PilotF5c.ivT72.j0Num : Int) G2Num.PilotF5c.ivT72.j0Exp) = true := by decide +kernel

#print axioms p72

end G2Num.PK3
