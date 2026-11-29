/-
G2NumX.CertS8bStmts2 (statements only): the stages S11, S13 and S14 of cert_of_verdict for core 5c restated under HypC2
of G2Num.CertStmts5e 388b7d9c (HypC2 iv = HypC iv ∧ DataCond5c iv, DataCond5c iv = iv.L ≤ 59 ∧ 0 ≤ iv.cwQ), the hypothesis of the
revised stage statements they use (stmt_S1_frame2, stmt_S5_schur2, stmt_S6_angles2, stmt_S10_classes2). Each conclusion is
unchanged:
- stmt_S11_pairs3: stmt_S11_pairs2 (G2NumX.CertS8bStmts d4529fde) with HypC2 in place of HypC and 0 ≤ cwQ;
- stmt_S13_c73: stmt_S13_c72 with HypC2 in place of HypC and 0 ≤ cwQ;
- stmt_S14_parity2: stmt_S14_parity (G2Num.CertStmts5c 8a450925) with HypC2 in place of HypC.
stmt_S12_c62 keeps HypC (its proof uses no stage statement).
-/
import G2Num.CertStmts5e

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-- **S11''** (C3)-(C5) under HypC2, with the core's thresholds -/
def stmt_S11_pairs3 : Prop :=
  ∀ iv : IvData, HypC2 iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s →
    ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassFacts iv (dataFOf iv s data0 etav av amv) → BlockFacts iv (dataFOf iv s data0 etav av amv) →
      ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ c : CertR,
        (∀ ty i, c.a2 ty i ≤ c.s2 * ahat 4 J ty i 2) ∧ (∀ ty i, c.a4 ty i ≤ c.s4 * ahat 4 J ty i 4) ∧
        (∀ ty i, c.a3 ty i ≤ side ty * (c.s3 * ahat 4 J ty i 3)) ∧
        (∀ d : PairD, d.topBottom → c.pp d ≤ pl 4 J d 2 - pl 4 J d 4) ∧
        (∀ d : PairD, d.topBottom → c.f0 d ≤ pl 4 J d 2 + pl 4 J d 4 + pl 4 J d 3) ∧
        (∀ d : PairD, d.valid → c.base d ≤ bsum 4 J d) ∧
        (∀ d : PairD, d.valid → ‖Q5 4 J (uTil 4 J d.tyL d.iL)‖ * ‖Q5 4 J (uTil 4 J d.tyR d.iR)‖ ≤ c.q55 d) ∧
        (∀ d : PairD, d.valid → ‖uTil 4 J d.tyL d.iL‖ * ‖epsL 4 J d.tyL d.iL‖ * ‖uTil 4 J d.tyR d.iR‖ * ‖epsL 4 J d.tyR d.iR‖ ≤ c.aa d) ∧
        (∀ d : PairD, d.valid → ratA 4 J d ≤ c.ra d) ∧ (∀ d : PairD, d.valid → ratB 4 J d ≤ c.rb d) ∧
        (c.s2 = 1 ∨ c.s2 = -1) ∧ (c.s3 = 1 ∨ c.s3 = -1) ∧ (c.s4 = 1 ∨ c.s4 = -1) ∧
        (∀ ty i, 0 < c.a2 ty i) ∧ (∀ ty i, 0 < c.a4 ty i) ∧ (∀ ty i, ty ≠ EType.h → 0 < c.a3 ty i) ∧
        (∀ d : PairD, d.topBottom → 0 < c.pp d) ∧ (∀ d : PairD, d.topBottom → 0 < c.f0 d) ∧
        (∀ d : PairD, d.valid → c.q55 d * c.ra d ^ c.mth d + c.aa d * c.rb d ^ c.mth d < c.base d) ∧
        (∀ d : PairD, d.valid → c.mth d ≤ 1) ∧
        (∀ d : PairD, c.mth d = mthC iv s (dataFOf iv s data0 etav av amv) d)

/-- **S13''** (C7) under HypC2: the same-column determinants are positive -/
def stmt_S13_c73 : Prop :=
  ∀ iv : IvData, HypC2 iv → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ∀ i i' : ℕ, 0 < c7det 4 J i i'

/-- **S14'** (C1 parity) under HypC2: φ3 is odd under the flip with a margin -/
def stmt_S14_parity2 : Prop :=
  ∀ iv : IvData, HypC2 iv → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ⟪phi 4 J 3, flipL 4 (phi 4 J 3)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) ∧
      (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) < 1

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S11_pairs3
#check @G2Num.Cert5c.stmt_S13_c73
#check @G2Num.Cert5c.stmt_S14_parity2
