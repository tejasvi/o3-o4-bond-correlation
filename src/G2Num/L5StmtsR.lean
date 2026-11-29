/-
G2Num.L5StmtsR (statements only; L5.4 vec mode, R-weighted, for core 5c, model 4
; D7): the rate-weighted leak of x ∈ P_L H is at most max(r_max, r_Q) times the core's vec-mode β. Since
T = K^{1/2} V K^{1/2}, R_τ T x = RKhalf τ (V (K^{1/2} x)). It is a link statement on VecMode2 norm_QL_RKhalf_vec, with
M = max(r_max, r_Q)·G_Q(δ) from VecMode3 rate_sqrt_kS_le_tri and VecMode1 Psi_ge_of_not_box (Ψ >= 2(L+1) above the cutoff), and the
β chain of L5CTa-c (betaV_holds). The rate bounds enter as hypotheses (r_max, r_Q real), so that the S10 owner instantiates them with
the core's rmax and tc.rQ through their L5 statements.
-/
import G2Num.L5StmtsV
import G2S4a.ZonalOps

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c MeasureTheory
open scoped InnerProductSpace

/-- **betaR**: the R-weighted vec-mode bound, conditional on β < BIG -/
def stmt_betaR : Prop :=
  (∀ L, hRecoupling4 G2Num.Link.sixjSqR L) → (∀ a b c d e f, 0 ≤ G2Num.Link.sixjSqR a b c d e f) →
  (∀ a b c d e f, G2Num.Link.sixjSqR a b c d e f ≠ 0 → adm a b c ∧ adm a e f ∧ adm d b f ∧ adm d e c) →
  ∀ (iv : IvData) (cf : Cfg) (st : States) {m : ℕ} (e : Fin m → Fin 3 → ℕ), Hyp4 iv cf → (tcOf iv cf).ok = true →
    iv.grid.signed = false → IsEnum iv.L e → StEnum st e → ∀ J ∈ Ivl iv, ∀ (τ : Fin 3) (rmax rQ : ℝ),
    (∀ l, l ≤ iv.L → |rate 4 l J| ≤ rmax) →
    (∀ l, iv.L + 1 ≤ l → |rate 4 l J| * Real.sqrt (kConc 4 l J) ≤ rQ * Real.sqrt (kConc 4 (iv.L + 1) J)) →
    ∀ x : Lp ℝ 2 (mu3 4), x ∈ Hinv 4 → PL 4 iv.L x = x →
    ∀ xa : Array Int, (∀ j : Fin m, |⟪eS 4 (e j), x⟫_ℝ| * 2 ^ P ≤ (xa[j.val]! : ℝ)) →
    beta (ctOfL iv cf st) xa < SI.BIG →
    ‖QL 4 iv.L (RKhalf 4 J τ (Vop 4 J (Khalf 4 J x)))‖ ≤ max rmax rQ * ((beta (ctOfL iv cf st) xa : ℝ) / 2 ^ Q)

end G2Num.L5

#check @G2Num.L5.stmt_betaR
