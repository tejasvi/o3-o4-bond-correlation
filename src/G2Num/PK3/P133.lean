/- G2Num.PK3.P133 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT133, entry 133 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv133

namespace G2Num.PK3

open G2Num.PairsB

theorem p133 :
    (pairsOkArr G2Num.PilotF5c.ivT133.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT133.iLo) (jLoD G2Num.PilotF5c.ivT133.j0Num G2Num.PilotF5c.ivT133.j0Exp G2Num.PilotF5c.ivT133.hNum G2Num.PilotF5c.ivT133.hExp) (G2Num.PilotF5c.ivT133.j0Exp + G2Num.PilotF5c.ivT133.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT133.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT133.iHi) (jHiD G2Num.PilotF5c.ivT133.j0Num G2Num.PilotF5c.ivT133.j0Exp G2Num.PilotF5c.ivT133.hNum G2Num.PilotF5c.ivT133.hExp) (G2Num.PilotF5c.ivT133.j0Exp + G2Num.PilotF5c.ivT133.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT133.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT133.iMid) (G2Num.PilotF5c.ivT133.j0Num : Int) G2Num.PilotF5c.ivT133.j0Exp) = true := by decide +kernel

#print axioms p133

end G2Num.PK3
