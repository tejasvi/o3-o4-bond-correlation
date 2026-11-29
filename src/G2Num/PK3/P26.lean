/- G2Num.PK3.P26 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT26, entry 26 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv26

namespace G2Num.PK3

open G2Num.PairsB

theorem p26 :
    (pairsOkArr G2Num.PilotF5c.ivT26.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT26.iLo) (jLoD G2Num.PilotF5c.ivT26.j0Num G2Num.PilotF5c.ivT26.j0Exp G2Num.PilotF5c.ivT26.hNum G2Num.PilotF5c.ivT26.hExp) (G2Num.PilotF5c.ivT26.j0Exp + G2Num.PilotF5c.ivT26.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT26.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT26.iHi) (jHiD G2Num.PilotF5c.ivT26.j0Num G2Num.PilotF5c.ivT26.j0Exp G2Num.PilotF5c.ivT26.hNum G2Num.PilotF5c.ivT26.hExp) (G2Num.PilotF5c.ivT26.j0Exp + G2Num.PilotF5c.ivT26.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT26.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT26.iMid) (G2Num.PilotF5c.ivT26.j0Num : Int) G2Num.PilotF5c.ivT26.j0Exp) = true := by decide +kernel

#print axioms p26

end G2Num.PK3
