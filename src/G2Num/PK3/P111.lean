/- G2Num.PK3.P111 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT111, entry 111 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv111

namespace G2Num.PK3

open G2Num.PairsB

theorem p111 :
    (pairsOkArr G2Num.PilotF5c.ivT111.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT111.iLo) (jLoD G2Num.PilotF5c.ivT111.j0Num G2Num.PilotF5c.ivT111.j0Exp G2Num.PilotF5c.ivT111.hNum G2Num.PilotF5c.ivT111.hExp) (G2Num.PilotF5c.ivT111.j0Exp + G2Num.PilotF5c.ivT111.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT111.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT111.iHi) (jHiD G2Num.PilotF5c.ivT111.j0Num G2Num.PilotF5c.ivT111.j0Exp G2Num.PilotF5c.ivT111.hNum G2Num.PilotF5c.ivT111.hExp) (G2Num.PilotF5c.ivT111.j0Exp + G2Num.PilotF5c.ivT111.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT111.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT111.iMid) (G2Num.PilotF5c.ivT111.j0Num : Int) G2Num.PilotF5c.ivT111.j0Exp) = true := by decide +kernel

#print axioms p111

end G2Num.PK3
