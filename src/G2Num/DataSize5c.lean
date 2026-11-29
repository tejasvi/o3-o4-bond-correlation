/-
G2Num.DataSize5c (core 5c, no proofs): the data-size condition G2Num.Link5c.DataSize as a Bool, dataSizeB, for evaluation in the
marked replay modules of the core-5c strip runs (the DataOK conditions, 2026-11-28): the exponents are at most Q, the frame has
4 · 3 · nS entries, and the Bessel pairs reach the indices the check reads (model 4: AE + 3, AEX + 2, 2L + 3 pairs; model 3:
AE + 2, AEX + 1, 2L + 2). The kernel-only link proves dataSizeB iv = true → Link5c.DataSize iv.
-/
import G2Num.PilotFullCore5c

namespace G2Num.PilotF5c

/-- the number of cut states of an interval (the structure the check builds) -/
def nSOf (iv : IvData) : Nat :=
  if iv.model == 3 then (G2Num.StripS3.buildStruct3 iv.L P).nS else (G2Num.StripS.buildStruct iv.L P).nS

/-- the data sizes and exponents the check reads -/
def dataSizeB (iv : IvData) : Bool :=
  decide (iv.j0Exp ≤ Q) && decide (iv.hExp ≤ Q) && ((unpackI iv.frames).size == 12 * nSOf iv) &&
    (if iv.model == 3 then
      decide (2 * (iv.L + 59 + 2) ≤ (unpackI iv.iLo).size) && decide (2 * (iv.L + 89 + 1) ≤ (unpackI iv.iHi).size) &&
        decide (2 * (2 * iv.L + 2) ≤ (unpackI iv.iMid).size)
    else
      decide (2 * (iv.L + 59 + 3) ≤ (unpackI iv.iLo).size) && decide (2 * (iv.L + 89 + 2) ≤ (unpackI iv.iHi).size) &&
        decide (2 * (2 * iv.L + 3) ≤ (unpackI iv.iMid).size))

end G2Num.PilotF5c
