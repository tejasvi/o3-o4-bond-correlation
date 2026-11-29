/- G2Num.PK3.P148 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT148, entry 148 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv148

namespace G2Num.PK3

open G2Num.PairsB

theorem p148 :
    (pairsOkArr G2Num.PilotF5c.ivT148.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT148.iLo) (jLoD G2Num.PilotF5c.ivT148.j0Num G2Num.PilotF5c.ivT148.j0Exp G2Num.PilotF5c.ivT148.hNum G2Num.PilotF5c.ivT148.hExp) (G2Num.PilotF5c.ivT148.j0Exp + G2Num.PilotF5c.ivT148.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT148.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT148.iHi) (jHiD G2Num.PilotF5c.ivT148.j0Num G2Num.PilotF5c.ivT148.j0Exp G2Num.PilotF5c.ivT148.hNum G2Num.PilotF5c.ivT148.hExp) (G2Num.PilotF5c.ivT148.j0Exp + G2Num.PilotF5c.ivT148.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT148.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT148.iMid) (G2Num.PilotF5c.ivT148.j0Num : Int) G2Num.PilotF5c.ivT148.j0Exp) = true := by decide +kernel

#print axioms p148

end G2Num.PK3
