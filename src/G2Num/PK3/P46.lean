/- G2Num.PK3.P46 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT46, entry 46 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv46

namespace G2Num.PK3

open G2Num.PairsB

theorem p46 :
    (pairsOkArr G2Num.PilotF5c.ivT46.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT46.iLo) (jLoD G2Num.PilotF5c.ivT46.j0Num G2Num.PilotF5c.ivT46.j0Exp G2Num.PilotF5c.ivT46.hNum G2Num.PilotF5c.ivT46.hExp) (G2Num.PilotF5c.ivT46.j0Exp + G2Num.PilotF5c.ivT46.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT46.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT46.iHi) (jHiD G2Num.PilotF5c.ivT46.j0Num G2Num.PilotF5c.ivT46.j0Exp G2Num.PilotF5c.ivT46.hNum G2Num.PilotF5c.ivT46.hExp) (G2Num.PilotF5c.ivT46.j0Exp + G2Num.PilotF5c.ivT46.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT46.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT46.iMid) (G2Num.PilotF5c.ivT46.j0Num : Int) G2Num.PilotF5c.ivT46.j0Exp) = true := by decide +kernel

#print axioms p46

end G2Num.PK3
