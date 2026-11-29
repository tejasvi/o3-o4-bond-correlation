/-
G2NumX.L5StmtsR3 (statements only;: stmt_betaR (G2Num.L5StmtsR e90602b2) at N = 3, renamed the
way the authors renamed stmt_betaV into stmt_betaV3 (G2Num.L5StmtsV3 d9de1b4b), by: the three sixjSqR
hypotheses become stmt_betaV3's two (∀ L, hRecoupling3 sixjR three0R L; three0R x y z ≠ 0 → adm x y z); Hyp4 -> Hyp3; the N
argument 4 -> 3 on rate, kConc, mu3, Hinv, PL, eS, QL, RKhalf, Vop and Khalf; the name stmt_betaR -> stmt_betaR3.
-/
import G2Num.L5StmtsV
import G2Num.L5StmtsN3
import G2S4a.ZonalOps

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c MeasureTheory
open scoped InnerProductSpace

/-- **betaR3**: the R-weighted vec-mode bound at N = 3, conditional on β < BIG -/
def stmt_betaR3 : Prop :=
  (∀ L, hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R L) → (∀ x y z, G2Num.Link.three0R x y z ≠ 0 → adm x y z) →
  ∀ (iv : IvData) (cf : Cfg) (st : States) {m : ℕ} (e : Fin m → Fin 3 → ℕ), Hyp3 iv cf → (tcOf iv cf).ok = true →
    iv.grid.signed = false → IsEnum iv.L e → StEnum st e → ∀ J ∈ Ivl iv, ∀ (τ : Fin 3) (rmax rQ : ℝ),
    (∀ l, l ≤ iv.L → |rate 3 l J| ≤ rmax) →
    (∀ l, iv.L + 1 ≤ l → |rate 3 l J| * Real.sqrt (kConc 3 l J) ≤ rQ * Real.sqrt (kConc 3 (iv.L + 1) J)) →
    ∀ x : Lp ℝ 2 (mu3 3), x ∈ Hinv 3 → PL 3 iv.L x = x →
    ∀ xa : Array Int, (∀ j : Fin m, |⟪eS 3 (e j), x⟫_ℝ| * 2 ^ P ≤ (xa[j.val]! : ℝ)) →
    beta (ctOfL iv cf st) xa < SI.BIG →
    ‖QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J x)))‖ ≤ max rmax rQ * ((beta (ctOfL iv cf st) xa : ℝ) / 2 ^ Q)

end G2Num.L5

#check @G2Num.L5.stmt_betaR3
