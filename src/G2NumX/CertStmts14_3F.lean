/-
G2NumX.CertStmts14_3 (statements only;: the N = 3 form of D8 statement
(G2NumX.CertStmts14 4f7655e5) by the documented N = 3 renames : HypC2 -> HypC2_3, the N argument 4 -> 3
on every model object, the def name stmt_S5_vertLeak -> stmt_S5_vertLeak_3F; body otherwise unchanged.
-/
import G2Num.CertStmtsSt3F
set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- **S5, vertical leak** (D8): s ‖Q_L T_X P_L‖ ≤ cQs and s ‖Q_L T_Y P_L‖ ≤ cQs at every t of the interval, with
s = c⁵ e^{-κ t} as in stmt_S5_schur5 -/
def stmt_S5_vertLeak_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → XOKF iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → orderOkOf iv = true → ∀ t, InI iv t →
    cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L (TX 3 (J0F iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        (cQsOf iv : ℝ) / 2 ^ Q ∧
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L (TY 3 (J0F iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        (cQsOf iv : ℝ) / 2 ^ Q

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S5_vertLeak_3F
