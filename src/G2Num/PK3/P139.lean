/- G2Num.PK3.P139 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT139, entry 139 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv139

namespace G2Num.PK3

open G2Num.PairsB

theorem p139 :
    (pairsOkArr G2Num.PilotF5c.ivT139.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT139.iLo) (jLoD G2Num.PilotF5c.ivT139.j0Num G2Num.PilotF5c.ivT139.j0Exp G2Num.PilotF5c.ivT139.hNum G2Num.PilotF5c.ivT139.hExp) (G2Num.PilotF5c.ivT139.j0Exp + G2Num.PilotF5c.ivT139.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT139.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT139.iHi) (jHiD G2Num.PilotF5c.ivT139.j0Num G2Num.PilotF5c.ivT139.j0Exp G2Num.PilotF5c.ivT139.hNum G2Num.PilotF5c.ivT139.hExp) (G2Num.PilotF5c.ivT139.j0Exp + G2Num.PilotF5c.ivT139.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT139.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT139.iMid) (G2Num.PilotF5c.ivT139.j0Num : Int) G2Num.PilotF5c.ivT139.j0Exp) = true := by decide +kernel

#print axioms p139

end G2Num.PK3
