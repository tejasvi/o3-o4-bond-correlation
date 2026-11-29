/-
G2NumX.CertStmts12 (statements only; the ruling D5 of 2026-11-28): stmt_S5_schur4 = stmt_S5_schur3 of
G2NumX.CertStmts10 7a8c6f8d plus three facts of the Schur step at every t of the interval, with s = c⁵ e^{-κ t}: the scaled
off-diagonal block s ‖Q_L S0 P_L‖ is at most cQs, the scaled tail block s ‖Q_L S0 Q_L‖ at most τ_s, and the lower ends
llo_k of lamT lie below the scaled eigenvalues s λ_k(P_L S0 P_L) of the compression. S10's growth factor
ρ = 1 + cQ2/((llo0 - τ_s) llo0) bounds λ1 / λ1(P_L S0 P_L) through them (G2S4a.dLam_le_schur_of_le).
-/
import G2NumX.CertStmts11

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- S5 (revised, D5): stmt_S5_schur3 and, at every t of the interval with s = c⁵ e^{-κ t}, s ‖Q_L S0 P_L‖ ≤ cQs,
s ‖Q_L S0 Q_L‖ ≤ τ_s and llo_k ≤ s λ_k(P_L S0 P_L) for k < 4 -/
def stmt_S5_schur4 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → orderOkOf iv = true →
    (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) (k + 1))) ∧
    (∀ t, InI iv t → cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q) ∧
    ∀ t, InI iv t →
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L QL 4 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
      ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤
        cR iv ^ 5 * Real.exp (-(kapR iv * t)) * dLam (PL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L) k

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S5_schur4
