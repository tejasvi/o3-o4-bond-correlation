/- G2Num.PK3.P19 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT19, entry 19 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv19

namespace G2Num.PK3

open G2Num.PairsB

theorem p19 :
    (pairsOkArr G2Num.PilotF5c.ivT19.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT19.iLo) (jLoD G2Num.PilotF5c.ivT19.j0Num G2Num.PilotF5c.ivT19.j0Exp G2Num.PilotF5c.ivT19.hNum G2Num.PilotF5c.ivT19.hExp) (G2Num.PilotF5c.ivT19.j0Exp + G2Num.PilotF5c.ivT19.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT19.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT19.iHi) (jHiD G2Num.PilotF5c.ivT19.j0Num G2Num.PilotF5c.ivT19.j0Exp G2Num.PilotF5c.ivT19.hNum G2Num.PilotF5c.ivT19.hExp) (G2Num.PilotF5c.ivT19.j0Exp + G2Num.PilotF5c.ivT19.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT19.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT19.iMid) (G2Num.PilotF5c.ivT19.j0Num : Int) G2Num.PilotF5c.ivT19.j0Exp) = true := by decide +kernel

#print axioms p19

end G2Num.PK3
