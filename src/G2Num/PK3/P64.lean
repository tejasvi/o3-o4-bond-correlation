/- G2Num.PK3.P64 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT64, entry 64 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv64

namespace G2Num.PK3

open G2Num.PairsB

theorem p64 :
    (pairsOkArr G2Num.PilotF5c.ivT64.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT64.iLo) (jLoD G2Num.PilotF5c.ivT64.j0Num G2Num.PilotF5c.ivT64.j0Exp G2Num.PilotF5c.ivT64.hNum G2Num.PilotF5c.ivT64.hExp) (G2Num.PilotF5c.ivT64.j0Exp + G2Num.PilotF5c.ivT64.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT64.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT64.iHi) (jHiD G2Num.PilotF5c.ivT64.j0Num G2Num.PilotF5c.ivT64.j0Exp G2Num.PilotF5c.ivT64.hNum G2Num.PilotF5c.ivT64.hExp) (G2Num.PilotF5c.ivT64.j0Exp + G2Num.PilotF5c.ivT64.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT64.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT64.iMid) (G2Num.PilotF5c.ivT64.j0Num : Int) G2Num.PilotF5c.ivT64.j0Exp) = true := by decide +kernel

#print axioms p64

end G2Num.PK3
