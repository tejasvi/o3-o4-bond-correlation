/-
G2Num.CertStmts5e (statements only; generated from the stage statements of G2Num.CertStmts5c 8a450925,
which stays unchanged; supersedes G2Num.CertStmts5d c55b4064; the rulings 2026-11-28):
- the data conditions of core 5c, DataCond5c iv := iv.L ≤ 59 ∧ 0 ≤ iv.cwQ, and HypC2 iv := HypC iv ∧ DataCond5c iv. L ≤ 59: buildBL's
  weight families read BI at every label l ≤ LV = 2L and BI has AE + 1 = L + 60 entries; it also gives L ≤ 63 for stmt_L53_struct.
  0 ≤ cwQ: core 5c does not check the sign of cw, and the factorization X~ = D A2 A1 D (S0.3) needs c ≥ 0. Both are decided per
  certified interval in the link;
- every stage that uses the S0 chain takes HypC2: stmt_S1_frame2, stmt_S2_lam5_2, stmt_S3_gaps3, stmt_S5_schur2, stmt_S5_eigs2,
  stmt_S6_angles2, stmt_S10_classes2 (S11-S14: own revisions);
- orderOkOf iv = true on S3, S5_schur and S6: their stage checks are symmetric under relabelling the four frames, their conclusions
  tie frame k to the eigenvalue k + 1 (GenLA; the authors);
- stmt_S10_classes2 also concludes ClassVecFacts and IterFacts (G2NumX.CertS8bStmts d4529fde, copied byte for byte).
Otherwise each statement is its CertStmts5c text.
-/
import G2Num.CertStmts5c
import G2NumX.CertS8bStmts

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory

/-- the data conditions of core 5c (decided per certified interval in the link) -/
def DataCond5c (iv : IvData) : Prop := iv.L ≤ 59 ∧ 0 ≤ iv.cwQ

/-- the stage hypothesis with the data conditions -/
def HypC2 (iv : IvData) : Prop := HypC iv ∧ DataCond5c iv

/-- S1 (revised): the frame norms, the Rayleigh quotients and the residuals, under HypC2 -/
def stmt_S1_frame2 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → ∀ k < 4,
    TM.Encl (G2Num.L5.hQ iv) (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t)) ∧
    TM.Encl (G2Num.L5.hQ iv) (frRho iv k) (rhoR iv k) ∧
    ∀ t, InI iv t →
      normR (fun i => (Xtil iv .S t).mulVec (vFr iv k t) i - midPoly (TM.midTM (frRho iv k)) t * vFr iv k t i) ≤
        (frRk iv k : ℝ) / 2 ^ Q

/-- S2 (revised): λ5 of the truncated family by Eckart-Young (lam5Frob), under HypC2 -/
def stmt_S2_lam5_2 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → ∀ t, InI iv t → eigR (Xtil iv .S t) 4 ≤ (lam5Of iv : ℝ) / 2 ^ Q

/-- S3 (revised; supersedes stmt_S3_gaps2 of CertStmts5d c55b4064): Temple and the gaps, under HypC2 and the order -/
def stmt_S3_gaps3 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → gapsOk iv = true → orderOkOf iv = true → ∀ k < 4, ∀ t, InI iv t →
    |eigR (Xtil iv .S t) k - rhoR iv k t| ≤
        ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q)) ∧
      ∀ j < nSt iv, j ≠ k → (gapOf iv k : ℝ) / 2 ^ Q ≤ |eigR (Xtil iv .S t) j - rhoR iv k t|

/-- S5 (revised): the Schur transfer, under HypC2 and the order (frame k is tied to the eigenvalue k + 1) -/
def stmt_S5_schur2 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → orderOkOf iv = true →
    (∀ k < 4, TM.Encl (G2Num.L5.hQ iv) (lamTOf iv k)
      (fun t => cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) (k + 1))) ∧
    ∀ t, InI iv t → cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q

/-- S5 eigenvalue facts (revised), under HypC2 (verdictOf contains orderOkOf) -/
def stmt_S5_eigs2 : Prop :=
  ∀ iv : IvData, HypC2 iv → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ∃ d12 d23 d34 d45 conv x22 : ℝ,
      d12 ≤ lam 4 J 1 - lam 4 J 2 ∧ d23 ≤ lam 4 J 2 - lam 4 J 3 ∧ d34 ≤ lam 4 J 3 - lam 4 J 4 ∧ d45 ≤ lam 4 J 4 - lam 4 J 5 ∧
      conv ≤ lam 4 J 2 + lam 4 J 4 - 2 * lam 4 J 3 ∧ lam 4 J 2 ^ 2 / (lam 4 J 1 * lam 4 J 4) ≤ x22 ∧
      0 < d12 ∧ 0 < d23 ∧ 0 < d34 ∧ 0 < d45 ∧ 0 < conv ∧ x22 < 1

/-- S6 (revised): Gram deviation, single-mode angles, block angle, under HypC2 and the order -/
def stmt_S6_angles2 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → angleOk iv = true → orderOkOf iv = true → ∀ t, InI iv t →
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q ∧
    (∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 4 (J0F iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    ∀ y ∈ Submodule.span ℝ (Set.range ![phi 4 (J0F iv + t) 2, phi 4 (J0F iv + t) 3, phi 4 (J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 4))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖

/-- S10 (revised): the class data, scalar (ClassFacts, BlockFacts) and vector (ClassVecFacts, IterFacts), under HypC2 -/
def stmt_S10_classes2 : Prop :=
  ∀ iv : IvData, HypC2 iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s → ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassFacts iv (dataFOf iv s data0 etav av amv) ∧ BlockFacts iv (dataFOf iv s data0 etav av amv) ∧
        ClassVecFacts iv s data0 (dataFOf iv s data0 etav av amv) etav av amv ∧ IterFacts iv s data0

end G2Num.Cert5c
