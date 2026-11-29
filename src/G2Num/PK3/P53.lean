/- G2Num.PK3.P53 (kernel-only, Mathlib-free; generated): the three Bessel-pair checks (pairsOkArr) of the strip interval G2Num.PilotF5c.ivT53, entry 53 of the strip N = 3 interval list,
by decide +kernel -/
import G2NumX.PairsChk
import G2Num.S4cN3t.Iv53

namespace G2Num.PK3

open G2Num.PairsB

theorem p53 :
    (pairsOkArr G2Num.PilotF5c.ivT53.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT53.iLo) (jLoD G2Num.PilotF5c.ivT53.j0Num G2Num.PilotF5c.ivT53.j0Exp G2Num.PilotF5c.ivT53.hNum G2Num.PilotF5c.ivT53.hExp) (G2Num.PilotF5c.ivT53.j0Exp + G2Num.PilotF5c.ivT53.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT53.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT53.iHi) (jHiD G2Num.PilotF5c.ivT53.j0Num G2Num.PilotF5c.ivT53.j0Exp G2Num.PilotF5c.ivT53.hNum G2Num.PilotF5c.ivT53.hExp) (G2Num.PilotF5c.ivT53.j0Exp + G2Num.PilotF5c.ivT53.hExp) &&
      pairsOkArr G2Num.PilotF5c.ivT53.model (G2Num.PilotF5c.unpackI G2Num.PilotF5c.ivT53.iMid) (G2Num.PilotF5c.ivT53.j0Num : Int) G2Num.PilotF5c.ivT53.j0Exp) = true := by decide +kernel

#print axioms p53

end G2Num.PK3
