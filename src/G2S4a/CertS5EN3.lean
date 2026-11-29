/- N = 3 port of G2S4a.CertS5E generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS5E (post-freeze; cert stage S5_eigs for cert_of_verdict, core 5c, model 4;. From the
conclusion of stmt_S5_schur on every verdict-passing interval: the eigenvalue gaps, the convexity and λ2²/(λ1 λ4) of the
certificate (stmt_S5_eigs). The existentials are the exact quantities; positivity comes from the verdict's checks (orderOkOf,
convLo, x22_4, schurOk1/2) through the TM enclosures, and c⁵ e^{-κt} > 0 from λ ≥ 0 (S0op_good). The core's numbers are never
unfolded (every link to them is a stated type checked by delta on the mirror's names only).
-/
import G2Num.CertStmtsSt3
import G2Num.L5StmtsN3
import G2S4a.LinkN3A
import G2S4a.TriN3
import G2S4a.S3S1FrameN3
import G2Num.CertStmts5c

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.Cert5c MeasureTheory

/-- the conclusion of stmt_S5_schur (CertStmts5c l.126), verbatim, at one interval -/
def S5ConclN3 (iv : IvData) : Prop :=
  (∀ k < 4, TM.Encl (G2Num.L5.hQ iv) (lamTOf iv k)
      (fun t => cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) (k + 1))) ∧
    ∀ t, InI iv t → cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q

theorem pt_loN3 (v : ℤ) : (SI.pt v).lo = v := rfl

/-! ### The verdict's checks used here -/

theorem verdict_partsN3 {iv : IvData} (h : verdictOf iv = true) :
    setupOk iv = true ∧ schurOk1 iv = true ∧ schurOk2 iv = true ∧ orderOkOf iv = true ∧ convLoOf iv > 0 ∧
      x22_4Of iv < SQ := by
  unfold verdictOf at h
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

theorem setup_posN3 {iv : IvData} (hs : setupOk iv = true) : 0 < G2Num.L5.J0Q iv - G2Num.L5.hQ iv := by
  simp only [setupOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨_, _, hD⟩ := hs
  exact hD

theorem hQ_realN3 (iv : IvData) (h : iv.hExp ≤ Q) : (G2Num.L5.hQ iv : ℝ) = G2Num.Link5c.hF iv * 2 ^ Q := by
  unfold G2Num.L5.hQ G2Num.Link5c.hF
  push_cast
  rw [show (2 : ℝ) ^ Q = 2 ^ (Q - iv.hExp) * 2 ^ iv.hExp by rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

theorem J0Q_realN3 (iv : IvData) (h : iv.j0Exp ≤ Q) : (G2Num.L5.J0Q iv : ℝ) = G2Num.Link5c.J0F iv * 2 ^ Q := by
  unfold G2Num.L5.J0Q G2Num.Link5c.J0F
  push_cast
  rw [show (2 : ℝ) ^ Q = 2 ^ (Q - iv.j0Exp) * 2 ^ iv.j0Exp by rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

/-- the point t = J - J0 of an interval's J is inside the interval of the Taylor models -/
theorem inI_of_memN3 {iv : IvData} (hh : iv.hExp ≤ Q) {J : ℝ}
    (hJ : J ∈ Set.Icc (G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) :
    InI iv (J - G2Num.Link5c.J0F iv) := by
  unfold InI
  rw [hQ_realN3 iv hh]
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have hab : |J - G2Num.Link5c.J0F iv| ≤ G2Num.Link5c.hF iv :=
    abs_sub_le_iff.mpr ⟨by linarith [hJ.2], by linarith [hJ.1]⟩
  exact mul_le_mul_of_nonneg_right hab hQp.le

/-- J > 0 on a verdict-passing interval -/
theorem J_posN3 {iv : IvData} (hs : setupOk iv = true) (hj : iv.j0Exp ≤ Q) (hh : iv.hExp ≤ Q) {J : ℝ}
    (hJ : J ∈ Set.Icc (G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) :
    0 < J := by
  have h1 := setup_posN3 hs
  have h2 : (0 : ℝ) < (G2Num.L5.J0Q iv : ℝ) - (G2Num.L5.hQ iv : ℝ) := by
    have h1' : ((0 : ℤ) : ℝ) < ((G2Num.L5.J0Q iv - G2Num.L5.hQ iv : ℤ) : ℝ) := Int.cast_lt.mpr h1
    push_cast at h1'
    exact h1'
  rw [J0Q_realN3 iv hj, hQ_realN3 iv hh] at h2
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have h3 : 0 < G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv := by
    by_contra hc
    push_neg at hc
    nlinarith
  linarith [hJ.1]

/-! ### S5_eigs -/

end G2S4a.Cert
