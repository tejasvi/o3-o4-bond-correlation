/- G2Num.PK3.P94 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT94, entry 94 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv94

namespace G2Num.PK3

open G2Num.PairsB

theorem p94 :
    (pairsOkArr G2Num.PilotF5c.ivT94.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT94.iLo) (jLoD G2Num.PilotF5c.ivT94.j0Num G2Num.PilotF5c.ivT94.j0Exp G2Num.PilotF5c.ivT94.hNum G2Num.PilotF5c.ivT94.hExp) (G2Num.PilotF5c.ivT94.j0Exp + G2Num.PilotF5c.ivT94.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT94.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT94.iHi) (jHiD G2Num.PilotF5c.ivT94.j0Num G2Num.PilotF5c.ivT94.j0Exp G2Num.PilotF5c.ivT94.hNum G2Num.PilotF5c.ivT94.hExp) (G2Num.PilotF5c.ivT94.j0Exp + G2Num.PilotF5c.ivT94.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT94.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT94.iMid) (G2Num.PilotF5c.ivT94.j0Num : Int) G2Num.PilotF5c.ivT94.j0Exp) = true := by decide +kernel

#print axioms p94

end G2Num.PK3
