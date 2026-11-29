/- generated from G2Num/Asm5d3.lean fa5052c9 (cert_assemble3, unchanged) -/
/-
G2Num.SJ3Y.AsmGen3X : the generic assembly of the certificate from the stage conclusions at N = 3 (
cert_assemble3, cert_assemble4 at model 3): c' is S11's c with d12..x22, par, det and c7 := c7det replaced, and m0 = 1.
-/
import G2Num.SJ3Y.CertS5eH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.ASM

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

theorem cert_assemble3 (J : ℝ) (c : CertR)
    (h1 : ∀ ty i, c.a2 ty i ≤ c.s2 * ahat 3 J ty i 2) (h2 : ∀ ty i, c.a4 ty i ≤ c.s4 * ahat 3 J ty i 4)
    (h3 : ∀ ty i, c.a3 ty i ≤ side ty * (c.s3 * ahat 3 J ty i 3))
    (h4 : ∀ d : PairD, d.topBottom → c.pp d ≤ pl 3 J d 2 - pl 3 J d 4)
    (h5 : ∀ d : PairD, d.topBottom → c.f0 d ≤ pl 3 J d 2 + pl 3 J d 4 + pl 3 J d 3)
    (h6 : ∀ d : PairD, d.valid → c.base d ≤ bsum 3 J d)
    (h7 : ∀ d : PairD, d.valid → ‖Q5 3 J (uTil 3 J d.tyL d.iL)‖ * ‖Q5 3 J (uTil 3 J d.tyR d.iR)‖ ≤ c.q55 d)
    (h8 : ∀ d : PairD, d.valid →
      ‖uTil 3 J d.tyL d.iL‖ * ‖epsL 3 J d.tyL d.iL‖ * ‖uTil 3 J d.tyR d.iR‖ * ‖epsL 3 J d.tyR d.iR‖ ≤ c.aa d)
    (h9 : ∀ d : PairD, d.valid → ratA 3 J d ≤ c.ra d) (h10 : ∀ d : PairD, d.valid → ratB 3 J d ≤ c.rb d)
    (h11 : c.s2 = 1 ∨ c.s2 = -1) (h12 : c.s3 = 1 ∨ c.s3 = -1) (h13 : c.s4 = 1 ∨ c.s4 = -1)
    (h14 : ∀ ty i, 0 < c.a2 ty i) (h15 : ∀ ty i, 0 < c.a4 ty i) (h16 : ∀ ty i, ty ≠ EType.h → 0 < c.a3 ty i)
    (h17 : ∀ d : PairD, d.topBottom → 0 < c.pp d) (h18 : ∀ d : PairD, d.topBottom → 0 < c.f0 d)
    (h19 : ∀ d : PairD, d.valid → c.q55 d * c.ra d ^ c.mth d + c.aa d * c.rb d ^ c.mth d < c.base d)
    (h20 : ∀ d : PairD, d.valid → c.mth d ≤ 1)
    (d12 d23 d34 d45 cnv x22 : ℝ)
    (hE : d12 ≤ lam 3 J 1 - lam 3 J 2 ∧ d23 ≤ lam 3 J 2 - lam 3 J 3 ∧ d34 ≤ lam 3 J 3 - lam 3 J 4 ∧
      d45 ≤ lam 3 J 4 - lam 3 J 5 ∧ cnv ≤ lam 3 J 2 + lam 3 J 4 - 2 * lam 3 J 3 ∧
      lam 3 J 2 ^ 2 / (lam 3 J 1 * lam 3 J 4) ≤ x22 ∧
      0 < d12 ∧ 0 < d23 ∧ 0 < d34 ∧ 0 < d45 ∧ 0 < cnv ∧ x22 < 1)
    (det : PairD → ℝ) (hdet1 : ∀ d : PairD, d.valid → d.m < c.mth d → det d ≤ pDet 3 J d)
    (hdet2 : ∀ d : PairD, d.valid → d.m < c.mth d → 0 < det d)
    (hc7 : ∀ i i' : ℕ, 0 < c7det 3 J i i') (par : ℝ)
    (hpar1 : ⟪phi 3 J 3, flipL 3 (phi 3 J 3)⟫_ℝ ≤ par) (hpar2 : par < 1) :
    ∃ (c' : CertR) (m0 : ℕ), Faithful 3 J c' ∧ Checklist c' m0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hE
  refine ⟨CertR.mk d12 d23 d34 d45 cnv x22 par c.s2 c.s3 c.s4 c.a2 c.a4 c.a3 c.pp c.f0 c.base c.q55 c.aa c.ra c.rb c.mth det
      (fun i i' => c7det 3 J i i'), 1, ?_, ?_⟩
  · exact ⟨e1, e2, e3, e4, e5, e6, hpar1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hdet1, fun i i' => le_refl _⟩
  · exact ⟨e7, e8, e9, e10, e11, e12, hpar2, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hdet2, hc7, le_refl 1⟩

end G2Num.CertSJ3Y.ASM
