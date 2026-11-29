/- G2Num.PK3.P16 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT16, entry 16 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv16

namespace G2Num.PK3

open G2Num.PairsB

theorem p16 :
    (pairsOkArr G2Num.PilotF5c.ivT16.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT16.iLo) (jLoD G2Num.PilotF5c.ivT16.j0Num G2Num.PilotF5c.ivT16.j0Exp G2Num.PilotF5c.ivT16.hNum G2Num.PilotF5c.ivT16.hExp) (G2Num.PilotF5c.ivT16.j0Exp + G2Num.PilotF5c.ivT16.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT16.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT16.iHi) (jHiD G2Num.PilotF5c.ivT16.j0Num G2Num.PilotF5c.ivT16.j0Exp G2Num.PilotF5c.ivT16.hNum G2Num.PilotF5c.ivT16.hExp) (G2Num.PilotF5c.ivT16.j0Exp + G2Num.PilotF5c.ivT16.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT16.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT16.iMid) (G2Num.PilotF5c.ivT16.j0Num : Int) G2Num.PilotF5c.ivT16.j0Exp) = true := by decide +kernel

#print axioms p16

end G2Num.PK3
