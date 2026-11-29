/-
G2Num.Asm5dA (kernel-only; rows in "Strip top assembly"): the parts of the
strip top assembly (DRAFT_num_strip_assembly_v1 1b64a20d §3, approved) that do not depend on CertStmts13's XOK forms: the verdict's setup
check and witnesses, HypC2 from the data conditions (hRecoupling4 by hRecoupling4_proved), 0 < J0F - hF, and the assembly of
the certificate from the stage conclusions (pure reals: c' = S11's c with d12..x22, par, det and c7 := c7det replaced; m0 = 1).
-/
import G2Num.L5S0a
import G2S4a.RacD
import G2Num.CertStmts5e

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem verdictOf_setupOk {iv : IvData} (h : verdictOf iv = true) : setupOk iv = true := by
  unfold verdictOf at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1

theorem verdictOf_wit {iv : IvData} (h : verdictOf iv = true) :
    ∃ s, itOf iv = some s ∧ ∃ data0, data0Of iv s = some data0 ∧
      ∃ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) := by
  unfold verdictOf at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, hm⟩ := h
  split at hm
  · exact absurd hm (by simp)
  · rename_i s hs
    refine ⟨s, hs, ?_⟩
    split at hm
    · exact absurd hm (by simp)
    · rename_i data0 hd
      refine ⟨data0, hd, ?_⟩
      simp only [Bool.and_eq_true] at hm
      obtain ⟨-, hm2⟩ := hm
      split at hm2
      · exact absurd hm2 (by simp)
      · rename_i etav av amv hf
        exact ⟨etav, av, amv, hf⟩

theorem hypC2_of {iv : IvData} (hm : iv.model = 4) (hD : DataOK iv) (hDC : DataCond5c iv) (hs : setupOk iv = true) :
    HypC2 iv :=
  ⟨⟨hm, hD, fun L => G2S4a.hRecoupling4_proved L, hs⟩, hDC⟩

theorem pos_of_hypC {iv : IvData} (hC : HypC iv) : 0 < J0F iv - hF iv := by
  obtain ⟨_, _, he, hhe, hpos, _⟩ := hyp4_of_hypC iv hC
  have h1 := G2Num.L5.J0Q_cast iv he
  have h2 := G2Num.L5.hQ_cast iv hhe
  have hq : (0 : ℝ) < ((G2Num.L5.J0Q iv : ℤ) : ℝ) - ((G2Num.L5.hQ iv : ℤ) : ℝ) := by
    have : (0 : ℤ) < G2Num.L5.J0Q iv - G2Num.L5.hQ iv := hpos
    exact_mod_cast sub_pos.mpr (by omega)
  rw [h1, h2] at hq
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  nlinarith

/-- the certificate from the stage conclusions (S11 pairs, S5 eigenvalue reals, S12 det, S13 c7det > 0, S14 par), m0 = 1 -/
theorem cert_assemble4 (J : ℝ) (c : CertR)
    (h1 : ∀ ty i, c.a2 ty i ≤ c.s2 * ahat 4 J ty i 2) (h2 : ∀ ty i, c.a4 ty i ≤ c.s4 * ahat 4 J ty i 4)
    (h3 : ∀ ty i, c.a3 ty i ≤ side ty * (c.s3 * ahat 4 J ty i 3))
    (h4 : ∀ d : PairD, d.topBottom → c.pp d ≤ pl 4 J d 2 - pl 4 J d 4)
    (h5 : ∀ d : PairD, d.topBottom → c.f0 d ≤ pl 4 J d 2 + pl 4 J d 4 + pl 4 J d 3)
    (h6 : ∀ d : PairD, d.valid → c.base d ≤ bsum 4 J d)
    (h7 : ∀ d : PairD, d.valid → ‖Q5 4 J (uTil 4 J d.tyL d.iL)‖ * ‖Q5 4 J (uTil 4 J d.tyR d.iR)‖ ≤ c.q55 d)
    (h8 : ∀ d : PairD, d.valid →
      ‖uTil 4 J d.tyL d.iL‖ * ‖epsL 4 J d.tyL d.iL‖ * ‖uTil 4 J d.tyR d.iR‖ * ‖epsL 4 J d.tyR d.iR‖ ≤ c.aa d)
    (h9 : ∀ d : PairD, d.valid → ratA 4 J d ≤ c.ra d) (h10 : ∀ d : PairD, d.valid → ratB 4 J d ≤ c.rb d)
    (h11 : c.s2 = 1 ∨ c.s2 = -1) (h12 : c.s3 = 1 ∨ c.s3 = -1) (h13 : c.s4 = 1 ∨ c.s4 = -1)
    (h14 : ∀ ty i, 0 < c.a2 ty i) (h15 : ∀ ty i, 0 < c.a4 ty i) (h16 : ∀ ty i, ty ≠ EType.h → 0 < c.a3 ty i)
    (h17 : ∀ d : PairD, d.topBottom → 0 < c.pp d) (h18 : ∀ d : PairD, d.topBottom → 0 < c.f0 d)
    (h19 : ∀ d : PairD, d.valid → c.q55 d * c.ra d ^ c.mth d + c.aa d * c.rb d ^ c.mth d < c.base d)
    (h20 : ∀ d : PairD, d.valid → c.mth d ≤ 1)
    (d12 d23 d34 d45 cnv x22 : ℝ)
    (hE : d12 ≤ lam 4 J 1 - lam 4 J 2 ∧ d23 ≤ lam 4 J 2 - lam 4 J 3 ∧ d34 ≤ lam 4 J 3 - lam 4 J 4 ∧
      d45 ≤ lam 4 J 4 - lam 4 J 5 ∧ cnv ≤ lam 4 J 2 + lam 4 J 4 - 2 * lam 4 J 3 ∧
      lam 4 J 2 ^ 2 / (lam 4 J 1 * lam 4 J 4) ≤ x22 ∧
      0 < d12 ∧ 0 < d23 ∧ 0 < d34 ∧ 0 < d45 ∧ 0 < cnv ∧ x22 < 1)
    (det : PairD → ℝ) (hdet1 : ∀ d : PairD, d.valid → d.m < c.mth d → det d ≤ pDet 4 J d)
    (hdet2 : ∀ d : PairD, d.valid → d.m < c.mth d → 0 < det d)
    (hc7 : ∀ i i' : ℕ, 0 < c7det 4 J i i') (par : ℝ)
    (hpar1 : ⟪phi 4 J 3, flipL 4 (phi 4 J 3)⟫_ℝ ≤ par) (hpar2 : par < 1) :
    ∃ (c' : CertR) (m0 : ℕ), Faithful 4 J c' ∧ Checklist c' m0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hE
  refine ⟨CertR.mk d12 d23 d34 d45 cnv x22 par c.s2 c.s3 c.s4 c.a2 c.a4 c.a3 c.pp c.f0 c.base c.q55 c.aa c.ra c.rb c.mth det
      (fun i i' => c7det 4 J i i'), 1, ?_, ?_⟩
  · exact ⟨e1, e2, e3, e4, e5, e6, hpar1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hdet1, fun i i' => le_refl _⟩
  · exact ⟨e7, e8, e9, e10, e11, e12, hpar2, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hdet2, hc7, le_refl 1⟩

end G2Num.Cert5c

#print axioms G2Num.Cert5c.verdictOf_setupOk
#print axioms G2Num.Cert5c.verdictOf_wit
#print axioms G2Num.Cert5c.hypC2_of
#print axioms G2Num.Cert5c.pos_of_hypC
#print axioms G2Num.Cert5c.cert_assemble4
