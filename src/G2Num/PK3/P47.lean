/- G2Num.PK3.P47 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT47, entry 47 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv47

namespace G2Num.PK3

open G2Num.PairsB

theorem p47 :
    (pairsOkArr G2Num.PilotF5c.ivT47.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT47.iLo) (jLoD G2Num.PilotF5c.ivT47.j0Num G2Num.PilotF5c.ivT47.j0Exp G2Num.PilotF5c.ivT47.hNum G2Num.PilotF5c.ivT47.hExp) (G2Num.PilotF5c.ivT47.j0Exp + G2Num.PilotF5c.ivT47.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT47.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT47.iHi) (jHiD G2Num.PilotF5c.ivT47.j0Num G2Num.PilotF5c.ivT47.j0Exp G2Num.PilotF5c.ivT47.hNum G2Num.PilotF5c.ivT47.hExp) (G2Num.PilotF5c.ivT47.j0Exp + G2Num.PilotF5c.ivT47.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT47.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT47.iMid) (G2Num.PilotF5c.ivT47.j0Num : Int) G2Num.PilotF5c.ivT47.j0Exp) = true := by decide +kernel

#print axioms p47

end G2Num.PK3
