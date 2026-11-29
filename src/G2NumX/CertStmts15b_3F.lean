/-
G2NumX.CertStmts15b_3 (statements only;: the N = 3 form of G2NumX.CertStmts15b
(dcb01fb6, H2 on H) by the documented N = 3 renames : HypC2 -> HypC2_3, the N argument 4 -> 3 on every
model object, the def name stmt_S5_rLeakH -> stmt_S5_rLeakH_3F; body otherwise unchanged.
-/
import G2NumX.CertStmts14_3F
set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- **S5, rate-weighted leak on H** (H2, with P_H in the first operator): for every row τ and real bounds r_max of the rates on the labels ≤ L and r_Q of
r_l k_l^{1/2} / k_{L+1}^{1/2} above L, s ‖Q_L RT P_L‖ ≤ max(r_max, r_Q) cQs and s ‖Q_L RT Q_L P_H‖ ≤ max(r_max, r_Q) τ_s at every
t of the interval, with RT = RKhalf τ ∘ V ∘ K^{1/2} and s = c⁵ e^{-κ t} as in stmt_S5_schur5 -/
def stmt_S5_rLeakH_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → XOKF iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → orderOkOf iv = true → ∀ t, InI iv t → ∀ (τ : Fin 3) (rmax rQ : ℝ),
    (∀ l, l ≤ iv.L → |rate 3 l (J0F iv + t)| ≤ rmax) →
    (∀ l, iv.L + 1 ≤ l → |rate 3 l (J0F iv + t)| * Real.sqrt (kConc 3 l (J0F iv + t)) ≤
      rQ * Real.sqrt (kConc 3 (iv.L + 1) (J0F iv + t))) →
    cR iv ^ 5 * Real.exp (-(kapR iv * t)) *
        ‖QL 3 iv.L ∘L (RKhalf 3 (J0F iv + t) τ ∘L Vop 3 (J0F iv + t) ∘L Khalf 3 (J0F iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        max rmax rQ * ((cQsOf iv : ℝ) / 2 ^ Q) ∧
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) *
        ‖QL 3 iv.L ∘L (RKhalf 3 (J0F iv + t) τ ∘L Vop 3 (J0F iv + t) ∘L Khalf 3 (J0F iv + t)) ∘L QL 3 iv.L ∘L PH 3‖ ≤
        max rmax rQ * ((tausOf iv : ℝ) / 2 ^ Q)

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S5_rLeakH_3F
