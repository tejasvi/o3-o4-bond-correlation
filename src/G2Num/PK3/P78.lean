/- G2Num.PK3.P78 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT78, entry 78 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv78

namespace G2Num.PK3

open G2Num.PairsB

theorem p78 :
    (pairsOkArr G2Num.PilotF5c.ivT78.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT78.iLo) (jLoD G2Num.PilotF5c.ivT78.j0Num G2Num.PilotF5c.ivT78.j0Exp G2Num.PilotF5c.ivT78.hNum G2Num.PilotF5c.ivT78.hExp) (G2Num.PilotF5c.ivT78.j0Exp + G2Num.PilotF5c.ivT78.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT78.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT78.iHi) (jHiD G2Num.PilotF5c.ivT78.j0Num G2Num.PilotF5c.ivT78.j0Exp G2Num.PilotF5c.ivT78.hNum G2Num.PilotF5c.ivT78.hExp) (G2Num.PilotF5c.ivT78.j0Exp + G2Num.PilotF5c.ivT78.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT78.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT78.iMid) (G2Num.PilotF5c.ivT78.j0Num : Int) G2Num.PilotF5c.ivT78.j0Exp) = true := by decide +kernel

#print axioms p78

end G2Num.PK3
