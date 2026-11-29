/- G2Num.PK3.P95 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT95, entry 95 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv95

namespace G2Num.PK3

open G2Num.PairsB

theorem p95 :
    (pairsOkArr G2Num.PilotF5c.ivT95.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT95.iLo) (jLoD G2Num.PilotF5c.ivT95.j0Num G2Num.PilotF5c.ivT95.j0Exp G2Num.PilotF5c.ivT95.hNum G2Num.PilotF5c.ivT95.hExp) (G2Num.PilotF5c.ivT95.j0Exp + G2Num.PilotF5c.ivT95.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT95.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT95.iHi) (jHiD G2Num.PilotF5c.ivT95.j0Num G2Num.PilotF5c.ivT95.j0Exp G2Num.PilotF5c.ivT95.hNum G2Num.PilotF5c.ivT95.hExp) (G2Num.PilotF5c.ivT95.j0Exp + G2Num.PilotF5c.ivT95.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT95.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT95.iMid) (G2Num.PilotF5c.ivT95.j0Num : Int) G2Num.PilotF5c.ivT95.j0Exp) = true := by decide +kernel

#print axioms p95

end G2Num.PK3
