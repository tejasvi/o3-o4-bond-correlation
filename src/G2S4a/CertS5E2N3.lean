/- N = 3 port of G2S4a.CertS5E2 generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS5E2 (post-freeze; cert stage S5_eigs,. stmt_S5_eigs2 (CertStmts5e l.61, HypC2_3) from
stmt_S5_schur3 (G2NumX/CertStmts10 7a8c6f8d: lamT holds the scaled λ_{k+1} at every t through TMMemAt). The argument is
CertS5E's at t = J - J0, with each TMMemAt fact turned into a TM.Encl'd function with the same value at t (encl_of_memAtN3).
-/
import G2S4a.CertS5EN3
import G2NumX.CertStmts10

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.Cert5c MeasureTheory

/-- a value held by a Taylor model at one t is the value at t of a function the model encloses -/
theorem encl_of_memAtN3 {h : ℤ} {f : TM} {t x : ℝ} (hm : TMMemAt f t x) : ∃ φ : ℝ → ℝ, TM.Encl h f φ ∧ φ t = x := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, hx⟩ := hm
  exact ⟨fun s => α0 + α1 * s + α2 * s ^ 2 + ρ * s ^ 3, ⟨α0, α1, α2, h0, h1, h2, fun s _ => ⟨ρ, hρ, rfl⟩⟩, hx.symm⟩

/-- the conclusion of stmt_S5_schur3 at an interval -/
def S5Concl3N3 (iv : IvData) : Prop :=
  (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) (k + 1))) ∧
    ∀ t, InI iv t → cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q

end G2S4a.Cert
