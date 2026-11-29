/- G2Num.PK3.P17 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT17, entry 17 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv17

namespace G2Num.PK3

open G2Num.PairsB

theorem p17 :
    (pairsOkArr G2Num.PilotF5c.ivT17.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT17.iLo) (jLoD G2Num.PilotF5c.ivT17.j0Num G2Num.PilotF5c.ivT17.j0Exp G2Num.PilotF5c.ivT17.hNum G2Num.PilotF5c.ivT17.hExp) (G2Num.PilotF5c.ivT17.j0Exp + G2Num.PilotF5c.ivT17.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT17.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT17.iHi) (jHiD G2Num.PilotF5c.ivT17.j0Num G2Num.PilotF5c.ivT17.j0Exp G2Num.PilotF5c.ivT17.hNum G2Num.PilotF5c.ivT17.hExp) (G2Num.PilotF5c.ivT17.j0Exp + G2Num.PilotF5c.ivT17.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT17.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT17.iMid) (G2Num.PilotF5c.ivT17.j0Num : Int) G2Num.PilotF5c.ivT17.j0Exp) = true := by decide +kernel

#print axioms p17

end G2Num.PK3
