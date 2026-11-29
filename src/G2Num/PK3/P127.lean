/- G2Num.PK3.P127 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT127, entry 127 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv127

namespace G2Num.PK3

open G2Num.PairsB

theorem p127 :
    (pairsOkArr G2Num.PilotF5c.ivT127.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT127.iLo) (jLoD G2Num.PilotF5c.ivT127.j0Num G2Num.PilotF5c.ivT127.j0Exp G2Num.PilotF5c.ivT127.hNum G2Num.PilotF5c.ivT127.hExp) (G2Num.PilotF5c.ivT127.j0Exp + G2Num.PilotF5c.ivT127.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT127.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT127.iHi) (jHiD G2Num.PilotF5c.ivT127.j0Num G2Num.PilotF5c.ivT127.j0Exp G2Num.PilotF5c.ivT127.hNum G2Num.PilotF5c.ivT127.hExp) (G2Num.PilotF5c.ivT127.j0Exp + G2Num.PilotF5c.ivT127.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT127.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT127.iMid) (G2Num.PilotF5c.ivT127.j0Num : Int) G2Num.PilotF5c.ivT127.j0Exp) = true := by decide +kernel

#print axioms p127

end G2Num.PK3
