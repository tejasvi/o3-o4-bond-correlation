/- G2Num.PK3.P166 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT166, entry 166 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv166

namespace G2Num.PK3

open G2Num.PairsB

theorem p166 :
    (pairsOkArr G2Num.PilotF5c.ivT166.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT166.iLo) (jLoD G2Num.PilotF5c.ivT166.j0Num G2Num.PilotF5c.ivT166.j0Exp G2Num.PilotF5c.ivT166.hNum G2Num.PilotF5c.ivT166.hExp) (G2Num.PilotF5c.ivT166.j0Exp + G2Num.PilotF5c.ivT166.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT166.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT166.iHi) (jHiD G2Num.PilotF5c.ivT166.j0Num G2Num.PilotF5c.ivT166.j0Exp G2Num.PilotF5c.ivT166.hNum G2Num.PilotF5c.ivT166.hExp) (G2Num.PilotF5c.ivT166.j0Exp + G2Num.PilotF5c.ivT166.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT166.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT166.iMid) (G2Num.PilotF5c.ivT166.j0Num : Int) G2Num.PilotF5c.ivT166.j0Exp) = true := by decide +kernel

#print axioms p166

end G2Num.PK3
