/- N = 3 port of G2S4a.CertS5E generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS5E (post-freeze; cert stage S5_eigs for cert_of_verdict, core 5c, model 4;. From the
conclusion of stmt_S5_schur on every verdict-passing interval: the eigenvalue gaps, the convexity and λ2²/(λ1 λ4) of the
certificate (stmt_S5_eigs). The existentials are the exact quantities; positivity comes from the verdict's checks (orderOkOf,
convLo, x22_4, schurOk1/2) through the TM enclosures, and c⁵ e^{-κt} > 0 from λ ≥ 0 (S0op_good). The core's numbers are never
unfolded (every link to them is a stated type checked by delta on the mirror's names only).
-/
import G2Num.CertStmtsSt3F
import G2Num.L5StmtsN3
import G2S4a.LinkN3A
import G2S4a.TriN3
import G2S4a.S3S1FrameN3
import G2Num.CertStmts5c
import G2S4a.CertS5EN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.Cert5c MeasureTheory



/-! ### The verdict's checks used here -/

theorem verdict_partsN3F {iv : IvData} (h : verdictOfF iv = true) :
    setupOk iv = true ∧ schurOk1 iv = true ∧ schurOk2 iv = true ∧ orderOkOf iv = true ∧ convLoOf iv > 0 ∧
      x22_4Of iv < SQ := by
  unfold verdictOfF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, _⟩, _⟩, _⟩, h1⟩, h2⟩, _⟩, hm⟩ := h
  refine ⟨hs, h1, h2, ?_⟩
  revert hm
  split
  · intro hm
    exact absurd hm (by simp)
  · split
    · intro hm
      exact absurd hm (by simp)
    · intro hm
      simp only [Bool.and_eq_true] at hm
      obtain ⟨_, hm⟩ := hm
      revert hm
      split
      · intro hm
        exact absurd hm (by simp)
      · intro hm
        simp only [Bool.and_eq_true] at hm
        obtain ⟨_, hm⟩ := hm
        revert hm
        split
        · intro hm
          exact absurd hm (by simp)
        · intro hm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, hc⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hx⟩, _⟩, _⟩ := hm
          exact ⟨ho, hc, hx⟩






/-! ### S5_eigs -/

end G2S4a.Cert
