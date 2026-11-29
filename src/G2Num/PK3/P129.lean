/- G2Num.PK3.P129 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT129, entry 129 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv129

namespace G2Num.PK3

open G2Num.PairsB

theorem p129 :
    (pairsOkArr G2Num.PilotF5c.ivT129.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT129.iLo) (jLoD G2Num.PilotF5c.ivT129.j0Num G2Num.PilotF5c.ivT129.j0Exp G2Num.PilotF5c.ivT129.hNum G2Num.PilotF5c.ivT129.hExp) (G2Num.PilotF5c.ivT129.j0Exp + G2Num.PilotF5c.ivT129.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT129.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT129.iHi) (jHiD G2Num.PilotF5c.ivT129.j0Num G2Num.PilotF5c.ivT129.j0Exp G2Num.PilotF5c.ivT129.hNum G2Num.PilotF5c.ivT129.hExp) (G2Num.PilotF5c.ivT129.j0Exp + G2Num.PilotF5c.ivT129.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT129.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT129.iMid) (G2Num.PilotF5c.ivT129.j0Num : Int) G2Num.PilotF5c.ivT129.j0Exp) = true := by decide +kernel

#print axioms p129

end G2Num.PK3
