/-
G2NumX.CertStmtsIR3 (statements only): stmt_iter_rad_3F, the N = 3 form of named hypothesis stmt_iter_rad
(G2NumX/CertS13 e689c775 l.23-26, the frozen set), with HypC2 replaced by HypC2_3 and nothing else changed (2026-11-28:
"the same text with HypC2 replaced by HypC2_3. You own this definition; no other module defines it"). Opens as in CertS13 l.20-21.
-/
import G2Num.CertStmtsS0_3
import G2Num.CertMirror5ccF

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-- N = 3: the radii dy, ed of stage 10 are nonnegative (stmt_iter_rad with HypC2 replaced by HypC2_3) -/
def stmt_iter_rad_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → verdictOfF iv = true → ∀ s : ItSt, itOfF iv = some s → ∀ data0 : Array CData,
    data0Of iv s = some data0 → 0 ≤ dyOfF iv s data0 ∧ 0 ≤ edOfF iv s data0

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_iter_rad_3F
