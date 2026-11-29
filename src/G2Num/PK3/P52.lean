/- G2Num.PK3.P52 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT52, entry 52 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv52

namespace G2Num.PK3

open G2Num.PairsB

theorem p52 :
    (pairsOkArr G2Num.PilotF5c.ivT52.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT52.iLo) (jLoD G2Num.PilotF5c.ivT52.j0Num G2Num.PilotF5c.ivT52.j0Exp G2Num.PilotF5c.ivT52.hNum G2Num.PilotF5c.ivT52.hExp) (G2Num.PilotF5c.ivT52.j0Exp + G2Num.PilotF5c.ivT52.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT52.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT52.iHi) (jHiD G2Num.PilotF5c.ivT52.j0Num G2Num.PilotF5c.ivT52.j0Exp G2Num.PilotF5c.ivT52.hNum G2Num.PilotF5c.ivT52.hExp) (G2Num.PilotF5c.ivT52.j0Exp + G2Num.PilotF5c.ivT52.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT52.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT52.iMid) (G2Num.PilotF5c.ivT52.j0Num : Int) G2Num.PilotF5c.ivT52.j0Exp) = true := by decide +kernel

#print axioms p52

end G2Num.PK3
