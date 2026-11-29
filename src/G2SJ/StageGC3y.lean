/- generated from StageGC3.lean db63dbb7 (the model-3 bIt fix; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.StageGC3 (executable definitions; Mathlib-free; the ruling 2026-11-28 on the sweep's (c)): the stage
"gap condition" of the small-J core c, N = 3, over the stage-3 and stage-5 records of G2SJ.Stage3 only (no new computation).
gapCondOkR decides the Davis-Kahan gap conditions of S6: the gap gap_l of frame l (measured by the core from the Rayleigh
quotients) is at most the lower separation of lamT_l from lamT_{l-1} and lamT_{l+1}, and at l = 3 from lam5full. lamT_l holds
the true eigenvalue λ_l (S5) and the compressed eigenvalue μ_l (S3 with the radius ≥ 0), so the check makes gap_l a lower
bound of the distance of λ_l from every other compressed eigenvalue, which the single-mode Davis-Kahan step needs. The text is
the strip's gapCondOkOf (G2NumX.CertStmts13) at the staged values: the same three clauses, the same comparisons;
the cores differ only in what the values hold (op mode: lamT and lam5full carry the vertical constant epsVs).
-/
import G2SJ.Stage3y

set_option autoImplicit false

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- stage "gap condition": the Davis-Kahan gap conditions at l < 4 over the staged values -/
def gapCondOkR (r : R0) (g : R3) (s : R5) : Bool :=
  (List.range 4).all fun l =>
    (!decide (0 < l) || decide (g.gaps[l]! ≤ TM.lower r.c (s.lamT[l - 1]! - s.lamT[l]!))) &&
      (!decide (l < 3) || decide (g.gaps[l]! ≤ TM.lower r.c (s.lamT[l]! - s.lamT[l + 1]!))) &&
      (!decide (l = 3) || decide (g.gaps[3]! ≤ s.llo[3]! - s.lam5full))

end G2Num.CertSJ3Y
