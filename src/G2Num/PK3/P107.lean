/- G2Num.PK3.P107 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT107, entry 107 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv107

namespace G2Num.PK3

open G2Num.PairsB

theorem p107 :
    (pairsOkArr G2Num.PilotF5c.ivT107.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT107.iLo) (jLoD G2Num.PilotF5c.ivT107.j0Num G2Num.PilotF5c.ivT107.j0Exp G2Num.PilotF5c.ivT107.hNum G2Num.PilotF5c.ivT107.hExp) (G2Num.PilotF5c.ivT107.j0Exp + G2Num.PilotF5c.ivT107.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT107.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT107.iHi) (jHiD G2Num.PilotF5c.ivT107.j0Num G2Num.PilotF5c.ivT107.j0Exp G2Num.PilotF5c.ivT107.hNum G2Num.PilotF5c.ivT107.hExp) (G2Num.PilotF5c.ivT107.j0Exp + G2Num.PilotF5c.ivT107.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT107.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT107.iMid) (G2Num.PilotF5c.ivT107.j0Num : Int) G2Num.PilotF5c.ivT107.j0Exp) = true := by decide +kernel

#print axioms p107

end G2Num.PK3
