/-
G2Num.L5StmtsV (statements only; L5.4 vec mode for core 5c, model 4; rows in, written before any proof): the
Combes-Thomas vector bound β of checkInterval (mkCT, beta) against VecMode2 norm_QL_Top_vec, with
G_Q(δ) = e^{-2δ(L+1)} √κ_Q^tri ≤ e^{-2δ(L+1)} √kapt and Λ(δ) = Σ_p (p+1)² k_p e^{2δp} ≤ the core's lamT at the grid point δ = d/2^Q.
-/
import G2Num.L5Stmts
import G2S4a.VecMode2
import G2S4a.LinkDefs

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c MeasureTheory
open scoped InnerProductSpace

/-- the CT data of an interval on the states st (checkInterval's ct) -/
def ctOfL (iv : IvData) (cf : Cfg) (st : States) : CTd :=
  mkCT iv.model cf (ksOf iv cf) (tcOf iv cf).kapt (SI.pt (J0Q iv + hQ iv)) (unpackI iv.grid) st

/-- position j of the states lists the labels of e j -/
def StEnum (st : States) {m : ℕ} (e : Fin m → Fin 3 → ℕ) : Prop :=
  ∀ j : Fin m, j.val < st.t.size ∧ j.val < st.h.size ∧ j.val < st.b.size ∧
    e j = ![st.t[j.val]!, st.h[j.val]!, st.b[j.val]!]

/-- the vec-mode β of the CT grid bounds ‖Q_L S0 x‖ for x ∈ P_L H (conditional on β < BIG) -/
def stmt_betaV : Prop :=
  (∀ L, hRecoupling4 G2Num.Link.sixjSqR L) → (∀ a b c d e f, 0 ≤ G2Num.Link.sixjSqR a b c d e f) →
  (∀ a b c d e f, G2Num.Link.sixjSqR a b c d e f ≠ 0 → adm a b c ∧ adm a e f ∧ adm d b f ∧ adm d e c) →
  ∀ (iv : IvData) (cf : Cfg) (st : States) {m : ℕ} (e : Fin m → Fin 3 → ℕ), Hyp4 iv cf → (tcOf iv cf).ok = true →
    iv.grid.signed = false → IsEnum iv.L e → StEnum st e → ∀ J ∈ Ivl iv, ∀ x : Lp ℝ 2 (mu3 4), x ∈ Hinv 4 →
    PL 4 iv.L x = x → ∀ xa : Array Int, (∀ j : Fin m, |⟪eS 4 (e j), x⟫_ℝ| * 2 ^ P ≤ (xa[j.val]! : ℝ)) →
    beta (ctOfL iv cf st) xa < SI.BIG →
    ‖QL 4 iv.L (S0op 4 J x)‖ ≤ (beta (ctOfL iv cf st) xa : ℝ) / 2 ^ Q

end G2Num.L5
