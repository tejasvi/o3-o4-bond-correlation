/- G2Num.PK3.P181 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT181, entry 181 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv181

namespace G2Num.PK3

open G2Num.PairsB

theorem p181 :
    (pairsOkArr G2Num.PilotF5c.ivT181.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT181.iLo) (jLoD G2Num.PilotF5c.ivT181.j0Num G2Num.PilotF5c.ivT181.j0Exp G2Num.PilotF5c.ivT181.hNum G2Num.PilotF5c.ivT181.hExp) (G2Num.PilotF5c.ivT181.j0Exp + G2Num.PilotF5c.ivT181.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT181.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT181.iHi) (jHiD G2Num.PilotF5c.ivT181.j0Num G2Num.PilotF5c.ivT181.j0Exp G2Num.PilotF5c.ivT181.hNum G2Num.PilotF5c.ivT181.hExp) (G2Num.PilotF5c.ivT181.j0Exp + G2Num.PilotF5c.ivT181.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT181.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT181.iMid) (G2Num.PilotF5c.ivT181.j0Num : Int) G2Num.PilotF5c.ivT181.j0Exp) = true := by decide +kernel

#print axioms p181

end G2Num.PK3
