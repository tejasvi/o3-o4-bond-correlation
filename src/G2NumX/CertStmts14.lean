/-
G2NumX.CertStmts14 (statements only; the ruling of 2026-11-28 on D8): the vertical leak of the insertion kinds.
The core's dE (G2Num.CertMirror5cb dEOf) adds 2 cQs yv0 for the cut leak of the vertical insertion, s ‖Q_L T_X y'‖ with
y' = x/⟨φ_1, x⟩ on the cut space. Its proof needs the truncation norm of T_X and T_Y from the cut space to its complement,
scaled as in S5's forms, below cQs. S5's proof holds both branches: TriMode norm_QL_TX_PL_le_tri and norm_QL_TY_PL_le_tri
have the right side of norm_QL_S0_PL_le_tri, so the cQ bound applies; KindNorm1's M1 gives the square-root branch from
the τ and λ_S bounds. A separate statement, so that stmt_S5_schur5 (G2NumX.CertStmts13 26949a10) stays unchanged; its
hypotheses are schur5's.
-/
import G2NumX.CertStmts13

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- **S5, vertical leak** (D8): s ‖Q_L T_X P_L‖ ≤ cQs and s ‖Q_L T_Y P_L‖ ≤ cQs at every t of the interval, with
s = c⁵ e^{-κ t} as in stmt_S5_schur5 -/
def stmt_S5_vertLeak : Prop :=
  ∀ iv : IvData, HypC2 iv → XOK iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → orderOkOf iv = true → ∀ t, InI iv t →
    cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 4 iv.L ∘L (TX 4 (J0F iv + t) ∘L PH 4) ∘L PL 4 iv.L‖ ≤
        (cQsOf iv : ℝ) / 2 ^ Q ∧
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 4 iv.L ∘L (TY 4 (J0F iv + t) ∘L PH 4) ∘L PL 4 iv.L‖ ≤
        (cQsOf iv : ℝ) / 2 ^ Q

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S5_vertLeak
