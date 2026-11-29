/- G2Num.PK4.P86 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv86, entry 86 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv86

namespace G2Num.PK4

open G2Num.PairsB

theorem p86 :
    (pairsOkArr G2Num.PilotF5c.iv86.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv86.iLo) (jLoD G2Num.PilotF5c.iv86.j0Num G2Num.PilotF5c.iv86.j0Exp G2Num.PilotF5c.iv86.hNum G2Num.PilotF5c.iv86.hExp) (G2Num.PilotF5c.iv86.j0Exp + G2Num.PilotF5c.iv86.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv86.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv86.iHi) (jHiD G2Num.PilotF5c.iv86.j0Num G2Num.PilotF5c.iv86.j0Exp G2Num.PilotF5c.iv86.hNum G2Num.PilotF5c.iv86.hExp) (G2Num.PilotF5c.iv86.j0Exp + G2Num.PilotF5c.iv86.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv86.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv86.iMid) (G2Num.PilotF5c.iv86.j0Num : Int) G2Num.PilotF5c.iv86.j0Exp) = true := by decide +kernel

#print axioms p86

end G2Num.PK4
