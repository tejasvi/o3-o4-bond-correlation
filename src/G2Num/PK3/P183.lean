/- G2Num.PK3.P183 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT183, entry 183 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv183

namespace G2Num.PK3

open G2Num.PairsB

theorem p183 :
    (pairsOkArr G2Num.PilotF5c.ivT183.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT183.iLo) (jLoD G2Num.PilotF5c.ivT183.j0Num G2Num.PilotF5c.ivT183.j0Exp G2Num.PilotF5c.ivT183.hNum G2Num.PilotF5c.ivT183.hExp) (G2Num.PilotF5c.ivT183.j0Exp + G2Num.PilotF5c.ivT183.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT183.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT183.iHi) (jHiD G2Num.PilotF5c.ivT183.j0Num G2Num.PilotF5c.ivT183.j0Exp G2Num.PilotF5c.ivT183.hNum G2Num.PilotF5c.ivT183.hExp) (G2Num.PilotF5c.ivT183.j0Exp + G2Num.PilotF5c.ivT183.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT183.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT183.iMid) (G2Num.PilotF5c.ivT183.j0Num : Int) G2Num.PilotF5c.ivT183.j0Exp) = true := by decide +kernel

#print axioms p183

end G2Num.PK3
