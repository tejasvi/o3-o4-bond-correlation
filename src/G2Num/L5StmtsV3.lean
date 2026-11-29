/-
G2Num.L5StmtsV3 (statements only; S4_3,): L5.4 vec mode for core 5c,
model 3: the Combes-Thomas vector bound β of checkInterval (mkCT at model 3, beta) against norm_QL_Top_vec3 (G2S4a.VecN3b,
d > 0: G_Q(δ) Λ0²/(1 - e^{-2δ})) and norm_QL_Top_vec0 (d = 0: √κ_Q^tri e^{2J}). stmt_betaV (G2Num.L5StmtsV) at N = 3.
-/
import G2Num.L5StmtsV
import G2Num.L5StmtsN3
import G2S4a.VecN3b

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c MeasureTheory
open scoped InnerProductSpace

/-- the vec-mode β of the CT grid bounds ‖Q_L S0 x‖ for x ∈ P_L H at N = 3 (conditional on β < BIG) -/
def stmt_betaV3 : Prop :=
  (∀ L, hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R L) → (∀ x y z, G2Num.Link.three0R x y z ≠ 0 → adm x y z) →
  ∀ (iv : IvData) (cf : Cfg) (st : States) {m : ℕ} (e : Fin m → Fin 3 → ℕ), Hyp3 iv cf → (tcOf iv cf).ok = true →
    iv.grid.signed = false → IsEnum iv.L e → StEnum st e → ∀ J ∈ Ivl iv, ∀ x : Lp ℝ 2 (mu3 3), x ∈ Hinv 3 →
    PL 3 iv.L x = x → ∀ xa : Array Int, (∀ j : Fin m, |⟪eS 3 (e j), x⟫_ℝ| * 2 ^ P ≤ (xa[j.val]! : ℝ)) →
    beta (ctOfL iv cf st) xa < SI.BIG →
    ‖QL 3 iv.L (S0op 3 J x)‖ ≤ (beta (ctOfL iv cf st) xa : ℝ) / 2 ^ Q

end G2Num.L5

#check @G2Num.L5.stmt_betaV3
