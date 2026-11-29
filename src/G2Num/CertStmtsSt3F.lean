/-
G2Num.CertStmtsSt3 (statements only; generated
): the strip's stage forms at N = 3 (core 5c, model 3), each the final
N = 4 form with Xtil -> Xtil3, HypC -> HypC3, HypC2 -> HypC2_3, the model objects' N argument 4 -> 3, embS 4 -> embS3 and the
derived names (rhoR3, vhatL3, sigF3, ClassFacts2_3, BlockFacts3, ClassVecFacts3F, IterFacts3F, stmt_*_3). Frame and eigenvalue
indices stay; XOKF, extraOkOfF and the mirror functions are model-generic and stay. Sources: G2Num.CertStmts5c 8a450925, G2Num.CertStmts5e 388b7d9c, G2NumX.CertStmts10 7a8c6f8d, G2NumX.CertS8bStmts d4529fde, G2NumX.CertStmts13 26949a10.
-/
import G2NumX.CertStmts13F
import G2Num.CertStmtsS0_3
import G2Num.CertStmtsSt3
import G2Num.CertMirror5cbF
import G2Num.CertMirror5ccF

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

section St3A

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace





end St3A

section St3B

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace


end St3B

section St3C

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-- N = 3 form of ClassVecFacts (G2NumX.CertS8bStmts d4529fde), generated -/
def ClassVecFacts3F (iv : IvData) (s : ItSt) (data0 dataF : Array CData) (etav av amv : Int) : Prop :=
  ∀ t, InI iv t → ∀ k < dataF.size, ∀ (ty : EType) (i : ℕ), typOf ty = dataF[k]!.typ → posOf ty i = dataF[k]!.pos →
    ∃ (μ : ℝ) (φ1 φE : ℝ → ℕ → ℝ), 0 < μ ∧ VT.Encl (G2Num.L5.hQ iv) dataF[k]!.L1 (nSt iv) φ1 ∧
      VT.Encl (G2Num.L5.hQ iv) dataF[k]!.LE (nSt iv) φE ∧
      ‖μ • L1 3 (J0F iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤
        ((devOfF iv s data0 dataF etav av amv k).1 : ℝ) / 2 ^ Q ∧
      ‖μ • LE 3 (J0F iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φE t)‖ ≤
        ((devOfF iv s data0 dataF etav av amv k).2 : ℝ) / 2 ^ Q

/-- N = 3 form of IterFacts (G2NumX.CertS8bStmts d4529fde), generated -/
def IterFacts3F (iv : IvData) (s : ItSt) (data0 : Array CData) : Prop :=
  ∀ t, InI iv t → ∀ i : ℕ, ∃ (μ : ℝ) (φ : ℝ → ℕ → ℝ), 0 < μ ∧ VT.Encl (G2Num.L5.hQ iv) s.1[min i (II + 1)]! (nSt iv) φ ∧
    ‖μ • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)) - embS3 (stE iv) (vecAt (nSt iv) φ t)‖ ≤
      ((dyOfF iv s data0 + (if II + 1 ≤ i then edOfF iv s data0 else 0) : ℤ) : ℝ) / 2 ^ Q * ‖vecAt (nSt iv) φ t‖

/-- N = 3 form of stmt_S12_c62 (G2NumX.CertS8bStmts d4529fde), generated -/
def stmt_S12_c62_3F : Prop :=
  ∀ iv : IvData, HypC3 iv → verdictOfF iv = true → ∀ s : ItSt, itOfF iv = some s →
    ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOfF iv s data0 = some (etav, av, amv) →
      ClassVecFacts3F iv s data0 (dataFOfF iv s data0 etav av amv) etav av amv →
      ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ det : PairD → ℝ,
        (∀ d : PairD, d.valid → d.m < mthC iv s (dataFOfF iv s data0 etav av amv) d → det d ≤ pDet 3 J d) ∧
        (∀ d : PairD, d.valid → d.m < mthC iv s (dataFOfF iv s data0 etav av amv) d → 0 < det d)

end St3C

section St3D

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory



end St3D

section St3E

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace


/-- N = 3 form of stmt_S5_schur5 (G2NumX.CertStmts13 26949a10), generated -/
def stmt_S5_schur5_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → XOKF iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → orderOkOf iv = true →
    (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) (k + 1))) ∧
    (∀ t, InI iv t → cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q) ∧
    ∀ t, InI iv t →
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
      ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤
        cR iv ^ 5 * Real.exp (-(kapR iv * t)) * dLam (PL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L PL 3 iv.L) k

/-- N = 3 form of stmt_S6_angles5 (G2NumX.CertStmts13 26949a10), generated -/
def stmt_S6_angles5_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → XOKF iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → angleOk iv = true → orderOkOf iv = true → ∀ t, InI iv t →
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q ∧
    (∀ l < 4, ‖vhatL3 iv l t - sigF3 iv l t • phi 3 (J0F iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    (∀ y ∈ Submodule.span ℝ (Set.range ![phi 3 (J0F iv + t) 2, phi 3 (J0F iv + t) 3, phi 3 (J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL3 iv 1 t, vhatL3 iv 2 t, vhatL3 iv 3 t]) : Set (Lp ℝ 2 (mu3 3))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖) ∧
    (∀ l < 4, ‖vhatL3 iv l t - ⟪phi 3 (J0F iv + t) (l + 1), vhatL3 iv l t⟫_ℝ • phi 3 (J0F iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q) ∧
    ∀ l < 4,
      let φS := dPhi (PL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L PL 3 iv.L) l
      ‖vhatL3 iv l t - ⟪φS, vhatL3 iv l t⟫_ℝ • φS‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q ∧
        ‖φS - ⟪phi 3 (J0F iv + t) (l + 1), φS⟫_ℝ • phi 3 (J0F iv + t) (l + 1)‖ ≤ (thTrOf iv l : ℝ) / 2 ^ Q

/-- N = 3 form of stmt_S5_eigs3 (G2NumX.CertStmts13 26949a10), generated -/
def stmt_S5_eigs3_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → XOKF iv → verdictOfF iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ∃ d12 d23 d34 d45 conv x22 : ℝ,
      d12 ≤ lam 3 J 1 - lam 3 J 2 ∧ d23 ≤ lam 3 J 2 - lam 3 J 3 ∧ d34 ≤ lam 3 J 3 - lam 3 J 4 ∧ d45 ≤ lam 3 J 4 - lam 3 J 5 ∧
      conv ≤ lam 3 J 2 + lam 3 J 4 - 2 * lam 3 J 3 ∧ lam 3 J 2 ^ 2 / (lam 3 J 1 * lam 3 J 4) ≤ x22 ∧
      0 < d12 ∧ 0 < d23 ∧ 0 < d34 ∧ 0 < d45 ∧ 0 < conv ∧ x22 < 1

/-- N = 3 form of stmt_S10_classes4 (G2NumX.CertStmts13 26949a10), generated -/
def stmt_S10_classes4_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → XOKF iv → verdictOfF iv = true → ∀ s : ItSt, itOfF iv = some s → ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOfF iv s data0 = some (etav, av, amv) →
      ClassFacts2_3 iv (dataFOfF iv s data0 etav av amv) ∧ BlockFacts3 iv (dataFOfF iv s data0 etav av amv) ∧
        ClassVecFacts3F iv s data0 (dataFOfF iv s data0 etav av amv) etav av amv ∧ IterFacts3F iv s data0

/-- N = 3 form of stmt_S11_pairs5 (G2NumX.CertStmts13 26949a10), generated -/
def stmt_S11_pairs5_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → XOKF iv → verdictOfF iv = true → ∀ s : ItSt, itOfF iv = some s →
    ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOfF iv s data0 = some (etav, av, amv) →
      ClassFacts2_3 iv (dataFOfF iv s data0 etav av amv) → BlockFacts3 iv (dataFOfF iv s data0 etav av amv) →
      ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ c : CertR,
        (∀ ty i, c.a2 ty i ≤ c.s2 * ahat 3 J ty i 2) ∧ (∀ ty i, c.a4 ty i ≤ c.s4 * ahat 3 J ty i 4) ∧
        (∀ ty i, c.a3 ty i ≤ side ty * (c.s3 * ahat 3 J ty i 3)) ∧
        (∀ d : PairD, d.topBottom → c.pp d ≤ pl 3 J d 2 - pl 3 J d 4) ∧
        (∀ d : PairD, d.topBottom → c.f0 d ≤ pl 3 J d 2 + pl 3 J d 4 + pl 3 J d 3) ∧
        (∀ d : PairD, d.valid → c.base d ≤ bsum 3 J d) ∧
        (∀ d : PairD, d.valid → ‖Q5 3 J (uTil 3 J d.tyL d.iL)‖ * ‖Q5 3 J (uTil 3 J d.tyR d.iR)‖ ≤ c.q55 d) ∧
        (∀ d : PairD, d.valid → ‖uTil 3 J d.tyL d.iL‖ * ‖epsL 3 J d.tyL d.iL‖ * ‖uTil 3 J d.tyR d.iR‖ * ‖epsL 3 J d.tyR d.iR‖ ≤ c.aa d) ∧
        (∀ d : PairD, d.valid → ratA 3 J d ≤ c.ra d) ∧ (∀ d : PairD, d.valid → ratB 3 J d ≤ c.rb d) ∧
        (c.s2 = 1 ∨ c.s2 = -1) ∧ (c.s3 = 1 ∨ c.s3 = -1) ∧ (c.s4 = 1 ∨ c.s4 = -1) ∧
        (∀ ty i, 0 < c.a2 ty i) ∧ (∀ ty i, 0 < c.a4 ty i) ∧ (∀ ty i, ty ≠ EType.h → 0 < c.a3 ty i) ∧
        (∀ d : PairD, d.topBottom → 0 < c.pp d) ∧ (∀ d : PairD, d.topBottom → 0 < c.f0 d) ∧
        (∀ d : PairD, d.valid → c.q55 d * c.ra d ^ c.mth d + c.aa d * c.rb d ^ c.mth d < c.base d) ∧
        (∀ d : PairD, d.valid → c.mth d ≤ 1) ∧
        (∀ d : PairD, c.mth d = mthC iv s (dataFOfF iv s data0 etav av amv) d)

end St3E

section St3F

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-- N = 3 form of stmt_S13_c74 (G2NumX.CertStmts13 26949a10), generated -/
def stmt_S13_c74_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → XOKF iv → verdictOfF iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ∀ i i' : ℕ, 0 < c7det 3 J i i'

/-- N = 3 form of stmt_S14_parity3 (G2NumX.CertStmts13 26949a10), generated -/
def stmt_S14_parity3_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → XOKF iv → verdictOfF iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ⟪phi 3 J 3, flipL 3 (phi 3 J 3)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) ∧
      (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) < 1

end St3F

end G2Num.Cert5c

#check @G2Num.Cert5c.rhoR3
#check @G2Num.Cert5c.vhatL3
#check @G2Num.Cert5c.sigF3
#check @G2Num.Cert5c.BlockFacts3
#check @G2Num.Cert5c.ClassFacts2_3
#check @G2Num.Cert5c.ClassVecFacts3F
#check @G2Num.Cert5c.IterFacts3F
#check @G2Num.Cert5c.stmt_S12_c62_3F
#check @G2Num.Cert5c.stmt_S1_frame2_3
#check @G2Num.Cert5c.stmt_S2_lam5_2_3
#check @G2Num.Cert5c.stmt_S3_gaps5_3
#check @G2Num.Cert5c.stmt_S5_schur5_3F
#check @G2Num.Cert5c.stmt_S6_angles5_3F
#check @G2Num.Cert5c.stmt_S5_eigs3_3F
#check @G2Num.Cert5c.stmt_S10_classes4_3F
#check @G2Num.Cert5c.stmt_S11_pairs5_3F
#check @G2Num.Cert5c.stmt_S13_c74_3F
#check @G2Num.Cert5c.stmt_S14_parity3_3F
