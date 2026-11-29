/- G2Num.PK3.P172 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT172, entry 172 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv172

namespace G2Num.PK3

open G2Num.PairsB

theorem p172 :
    (pairsOkArr G2Num.PilotF5c.ivT172.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT172.iLo) (jLoD G2Num.PilotF5c.ivT172.j0Num G2Num.PilotF5c.ivT172.j0Exp G2Num.PilotF5c.ivT172.hNum G2Num.PilotF5c.ivT172.hExp) (G2Num.PilotF5c.ivT172.j0Exp + G2Num.PilotF5c.ivT172.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT172.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT172.iHi) (jHiD G2Num.PilotF5c.ivT172.j0Num G2Num.PilotF5c.ivT172.j0Exp G2Num.PilotF5c.ivT172.hNum G2Num.PilotF5c.ivT172.hExp) (G2Num.PilotF5c.ivT172.j0Exp + G2Num.PilotF5c.ivT172.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT172.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT172.iMid) (G2Num.PilotF5c.ivT172.j0Num : Int) G2Num.PilotF5c.ivT172.j0Exp) = true := by decide +kernel

#print axioms p172

end G2Num.PK3
