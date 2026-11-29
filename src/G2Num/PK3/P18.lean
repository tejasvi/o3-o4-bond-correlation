/- G2Num.PK3.P18 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT18, entry 18 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv18

namespace G2Num.PK3

open G2Num.PairsB

theorem p18 :
    (pairsOkArr G2Num.PilotF5c.ivT18.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT18.iLo) (jLoD G2Num.PilotF5c.ivT18.j0Num G2Num.PilotF5c.ivT18.j0Exp G2Num.PilotF5c.ivT18.hNum G2Num.PilotF5c.ivT18.hExp) (G2Num.PilotF5c.ivT18.j0Exp + G2Num.PilotF5c.ivT18.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT18.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT18.iHi) (jHiD G2Num.PilotF5c.ivT18.j0Num G2Num.PilotF5c.ivT18.j0Exp G2Num.PilotF5c.ivT18.hNum G2Num.PilotF5c.ivT18.hExp) (G2Num.PilotF5c.ivT18.j0Exp + G2Num.PilotF5c.ivT18.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT18.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT18.iMid) (G2Num.PilotF5c.ivT18.j0Num : Int) G2Num.PilotF5c.ivT18.j0Exp) = true := by decide +kernel

#print axioms p18

end G2Num.PK3
