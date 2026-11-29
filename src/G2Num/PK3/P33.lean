/- G2Num.PK3.P33 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT33, entry 33 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv33

namespace G2Num.PK3

open G2Num.PairsB

theorem p33 :
    (pairsOkArr G2Num.PilotF5c.ivT33.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT33.iLo) (jLoD G2Num.PilotF5c.ivT33.j0Num G2Num.PilotF5c.ivT33.j0Exp G2Num.PilotF5c.ivT33.hNum G2Num.PilotF5c.ivT33.hExp) (G2Num.PilotF5c.ivT33.j0Exp + G2Num.PilotF5c.ivT33.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT33.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT33.iHi) (jHiD G2Num.PilotF5c.ivT33.j0Num G2Num.PilotF5c.ivT33.j0Exp G2Num.PilotF5c.ivT33.hNum G2Num.PilotF5c.ivT33.hExp) (G2Num.PilotF5c.ivT33.j0Exp + G2Num.PilotF5c.ivT33.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT33.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT33.iMid) (G2Num.PilotF5c.ivT33.j0Num : Int) G2Num.PilotF5c.ivT33.j0Exp) = true := by decide +kernel

#print axioms p33

end G2Num.PK3
