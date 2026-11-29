/- G2Num.PK4.P121 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv121, entry 121 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv121

namespace G2Num.PK4

open G2Num.PairsB

theorem p121 :
    (pairsOkArr G2Num.PilotF5c.iv121.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv121.iLo) (jLoD G2Num.PilotF5c.iv121.j0Num G2Num.PilotF5c.iv121.j0Exp G2Num.PilotF5c.iv121.hNum G2Num.PilotF5c.iv121.hExp) (G2Num.PilotF5c.iv121.j0Exp + G2Num.PilotF5c.iv121.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv121.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv121.iHi) (jHiD G2Num.PilotF5c.iv121.j0Num G2Num.PilotF5c.iv121.j0Exp G2Num.PilotF5c.iv121.hNum G2Num.PilotF5c.iv121.hExp) (G2Num.PilotF5c.iv121.j0Exp + G2Num.PilotF5c.iv121.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv121.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv121.iMid) (G2Num.PilotF5c.iv121.j0Num : Int) G2Num.PilotF5c.iv121.j0Exp) = true := by decide +kernel

#print axioms p121

end G2Num.PK4
