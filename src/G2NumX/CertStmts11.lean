/-
G2NumX.CertStmts11 (statements only; the ruling D4 of 2026-11-28): stmt_S6_angles4 = stmt_S6_angles3 of
G2NumX.CertStmts10 7a8c6f8d plus the two halves of the single-mode angles θ_l = thDK_l + thTr_l (CertMirror5c thetaOf): the
sine of the angle between v̂_l and the l-th eigenvector φS of the compression P_L S0 P_L is at most thDK_l, and that between φS
and φ_{l+1} at most thTr_l. The core's dy rests on φS (u_j = ⟨φS, x_j⟩ = λS^j u_0; κ0 = 1 - thTr0 (1 + ε(0))). Both are sine
forms, so the orientation of φS does not enter; with unit vectors, G2S4a.sin_triangle gives angles3's sine conjunct from them.
-/
import G2NumX.CertStmts10

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- S6 (revised, D4): stmt_S6_angles3 and, for each l < 4 with φS the l-th deflation eigenvector of P_L S0 P_L, the sine
bounds ‖v̂_l - ⟨φS, v̂_l⟩ φS‖ ≤ thDK_l and ‖φS - ⟨φ_{l+1}, φS⟩ φ_{l+1}‖ ≤ thTr_l -/
def stmt_S6_angles4 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → angleOk iv = true → orderOkOf iv = true → ∀ t, InI iv t →
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q ∧
    (∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 4 (J0F iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    (∀ y ∈ Submodule.span ℝ (Set.range ![phi 4 (J0F iv + t) 2, phi 4 (J0F iv + t) 3, phi 4 (J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 4))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖) ∧
    (∀ l < 4, ‖vhatL iv l t - ⟪phi 4 (J0F iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 4 (J0F iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q) ∧
    ∀ l < 4,
      let φS := dPhi (PL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L) l
      ‖vhatL iv l t - ⟪φS, vhatL iv l t⟫_ℝ • φS‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q ∧
        ‖φS - ⟪phi 4 (J0F iv + t) (l + 1), φS⟫_ℝ • phi 4 (J0F iv + t) (l + 1)‖ ≤ (thTrOf iv l : ℝ) / 2 ^ Q

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S6_angles4
