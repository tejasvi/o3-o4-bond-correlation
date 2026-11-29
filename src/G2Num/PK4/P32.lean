/- G2Num.PK4.P32 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.iv32, entry 32 of the strip N = 4 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN4c.Iv32

namespace G2Num.PK4

open G2Num.PairsB

theorem p32 :
    (pairsOkArr G2Num.PilotF5c.iv32.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv32.iLo) (jLoD G2Num.PilotF5c.iv32.j0Num G2Num.PilotF5c.iv32.j0Exp G2Num.PilotF5c.iv32.hNum G2Num.PilotF5c.iv32.hExp) (G2Num.PilotF5c.iv32.j0Exp + G2Num.PilotF5c.iv32.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv32.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv32.iHi) (jHiD G2Num.PilotF5c.iv32.j0Num G2Num.PilotF5c.iv32.j0Exp G2Num.PilotF5c.iv32.hNum G2Num.PilotF5c.iv32.hExp) (G2Num.PilotF5c.iv32.j0Exp + G2Num.PilotF5c.iv32.hExp) &&
      pairsOkArr G2Num.PilotF5c.iv32.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.iv32.iMid) (G2Num.PilotF5c.iv32.j0Num : Int) G2Num.PilotF5c.iv32.j0Exp) = true := by decide +kernel

#print axioms p32

end G2Num.PK4
