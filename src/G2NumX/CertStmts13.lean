/-
G2NumX.CertStmts13 (statements only; the rulings of 2026-11-28 on STOP 2, STOP 3 and STOP 4, and
the final bundle after condition sweep): the restaged forms.
- STOP 2 (accepted): the order ρ_0 > ρ_1 > ρ_2 > ρ_3 that the S3 matching needs follows from orderOkOf only with schurOk1
  (rlo_k > τ_s keeps the lamT radii ≥ 0); stmt_S3_gaps5 := stmt_S3_gaps4 (G2NumX.CertStmtsSep c2033eb6) + schurOk1 iv = true.
- The bundle: extraOkOf iv := sepOkOf (G2NumX.CertStmtsSep) && scaleOkOf (lloOf iv 0 ≤ BIG; it replaces cxl > 0) &&
  betaItOkOf (the beta of the core's iterates below BIG; form) && betaFrOkOf (the beta inside bvOf l below BIG for
  the four frames l < 4) && !iv.grid.signed && gapCondOkOf (STOP 4: the Davis-Kahan gaps of the compression P_L S0 P_L,
  G2S4a.Cert.GapCond as a Bool); XOK iv := extraOkOf iv = true.
- STOP 3 (cascade): every form resting on the S3 matching gains the one hypothesis XOK iv right after HypC2, body unchanged:
  stmt_S5_schur5 (schur4, G2NumX.CertStmts12 be88a4d3), stmt_S6_angles5 (angles4, G2NumX.CertStmts11 b865a305),
  stmt_S5_eigs3 (eigs2, G2Num.CertStmts5e 388b7d9c), stmt_S10_classes4 and stmt_S11_pairs5 (classes3 and pairs4,
  G2NumX.CertStmts10 7a8c6f8d), stmt_S13_c74 and stmt_S14_parity3 (c73 and parity2, G2NumX.CertS8bStmts2 ceeec0f5; written
  in a section with that file's opens).
-/
import G2NumX.CertStmtsSep
import G2NumX.CertStmts12
import G2NumX.CertS8bStmts2

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

section CertStmts13A

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- S3 (restaged, STOP 2): stmt_S3_gaps4 with schurOk1 iv = true -/
def stmt_S3_gaps5 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → gapsOk iv = true → orderOkOf iv = true → sepOkOf iv = true →
    schurOk1 iv = true → ∀ k < 4, ∀ t, InI iv t →
    |eigR (Xtil iv .S t) k - rhoR iv k t| ≤
        ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q)) ∧
      ∀ j < nSt iv, j ≠ k → (gapOf iv k : ℝ) / 2 ^ Q ≤ |eigR (Xtil iv .S t) j - rhoR iv k t|

/-! ### The bundle -/

/-- the scale check: lloOf iv 0 ≤ BIG (the authors: it replaces cxl > 0; a BIG bx_j gives trelA ≥ SQ against trel < SQ/2) -/
def scaleOkOf (iv : IvData) : Bool := decide (lloOf iv 0 ≤ SI.BIG)

/-- the beta of every iterate s.1[j], j < II + 2, of the core's iteration is below BIG (form) -/
def betaItOkOf (iv : IvData) : Bool :=
  match itOf iv with
  | none => true
  | some s => (List.range' 0 (II + 2)).all fun j => decide (beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)

/-- the beta inside bvOf l is below BIG for the four frame vectors l < 4 -/
def betaFrOkOf (iv : IvData) : Bool :=
  (List.range 4).all fun l => decide (beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax < SI.BIG)

/-- STOP 4: the Davis-Kahan gap conditions of the compression P_L S0 P_L at l < 4 (G2S4a.Cert.GapCond as a Bool) -/
def gapCondOkOf (iv : IvData) : Bool :=
  (List.range 4).all fun l =>
    (!decide (0 < l) || decide (gapOf iv l ≤ TM.lower (ctxOf iv) (lamTOf iv (l - 1) - lamTOf iv l))) &&
      (!decide (l < 3) || decide (gapOf iv l ≤ TM.lower (ctxOf iv) (lamTOf iv l - lamTOf iv (l + 1)))) &&
      (!decide (l = 3) || decide (gapOf iv 3 ≤ lloOf iv 3 - lam5fullOf iv))

/-- the extra checks of the restaged chain, one Bool -/
def extraOkOf (iv : IvData) : Bool :=
  sepOkOf iv && scaleOkOf iv && betaItOkOf iv && betaFrOkOf iv && !iv.grid.signed && gapCondOkOf iv

/-- the cascade hypothesis -/
def XOK (iv : IvData) : Prop := extraOkOf iv = true

/-! ### The cascade forms (predecessor + XOK iv after HypC2, body unchanged) -/

/-- S5 (cascade): stmt_S5_schur4 (G2NumX.CertStmts12) with XOK iv -/
def stmt_S5_schur5 : Prop :=
  ∀ iv : IvData, HypC2 iv → XOK iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → orderOkOf iv = true →
    (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) (k + 1))) ∧
    (∀ t, InI iv t → cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q) ∧
    ∀ t, InI iv t →
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L QL 4 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
      ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤
        cR iv ^ 5 * Real.exp (-(kapR iv * t)) * dLam (PL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L) k

/-- S6 (cascade): stmt_S6_angles4 (G2NumX.CertStmts11) with XOK iv -/
def stmt_S6_angles5 : Prop :=
  ∀ iv : IvData, HypC2 iv → XOK iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → angleOk iv = true → orderOkOf iv = true → ∀ t, InI iv t →
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q ∧
    (∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 4 (J0F iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    (∀ y ∈ Submodule.span ℝ (Set.range ![phi 4 (J0F iv + t) 2, phi 4 (J0F iv + t) 3, phi 4 (J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 4))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖) ∧
    (∀ l < 4, ‖vhatL iv l t - ⟪phi 4 (J0F iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 4 (J0F iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q) ∧
    ∀ l < 4,
      let φS := dPhi (PL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L) l
      ‖vhatL iv l t - ⟪φS, vhatL iv l t⟫_ℝ • φS‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q ∧
        ‖φS - ⟪phi 4 (J0F iv + t) (l + 1), φS⟫_ℝ • phi 4 (J0F iv + t) (l + 1)‖ ≤ (thTrOf iv l : ℝ) / 2 ^ Q

/-- S5_eigs (cascade): stmt_S5_eigs2 (G2Num.CertStmts5e) with XOK iv -/
def stmt_S5_eigs3 : Prop :=
  ∀ iv : IvData, HypC2 iv → XOK iv → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ∃ d12 d23 d34 d45 conv x22 : ℝ,
      d12 ≤ lam 4 J 1 - lam 4 J 2 ∧ d23 ≤ lam 4 J 2 - lam 4 J 3 ∧ d34 ≤ lam 4 J 3 - lam 4 J 4 ∧ d45 ≤ lam 4 J 4 - lam 4 J 5 ∧
      conv ≤ lam 4 J 2 + lam 4 J 4 - 2 * lam 4 J 3 ∧ lam 4 J 2 ^ 2 / (lam 4 J 1 * lam 4 J 4) ≤ x22 ∧
      0 < d12 ∧ 0 < d23 ∧ 0 < d34 ∧ 0 < d45 ∧ 0 < conv ∧ x22 < 1

/-- S10 (cascade): stmt_S10_classes3 (G2NumX.CertStmts10) with XOK iv -/
def stmt_S10_classes4 : Prop :=
  ∀ iv : IvData, HypC2 iv → XOK iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s → ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassFacts2 iv (dataFOf iv s data0 etav av amv) ∧ BlockFacts iv (dataFOf iv s data0 etav av amv) ∧
        ClassVecFacts iv s data0 (dataFOf iv s data0 etav av amv) etav av amv ∧ IterFacts iv s data0

/-- S11 (cascade): stmt_S11_pairs4 (G2NumX.CertStmts10) with XOK iv -/
def stmt_S11_pairs5 : Prop :=
  ∀ iv : IvData, HypC2 iv → XOK iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s →
    ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassFacts2 iv (dataFOf iv s data0 etav av amv) → BlockFacts iv (dataFOf iv s data0 etav av amv) →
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

end CertStmts13A

section CertStmts13B

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-- S13 (cascade): stmt_S13_c73 (G2NumX.CertS8bStmts2) with XOK iv -/
def stmt_S13_c74 : Prop :=
  ∀ iv : IvData, HypC2 iv → XOK iv → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ∀ i i' : ℕ, 0 < c7det 4 J i i'

/-- S14 (cascade): stmt_S14_parity2 (G2NumX.CertS8bStmts2) with XOK iv -/
def stmt_S14_parity3 : Prop :=
  ∀ iv : IvData, HypC2 iv → XOK iv → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ⟪phi 4 J 3, flipL 4 (phi 4 J 3)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) ∧
      (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) < 1

end CertStmts13B

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S3_gaps5
#check @G2Num.Cert5c.scaleOkOf
#check @G2Num.Cert5c.betaItOkOf
#check @G2Num.Cert5c.betaFrOkOf
#check @G2Num.Cert5c.gapCondOkOf
#check @G2Num.Cert5c.extraOkOf
#check @G2Num.Cert5c.XOK
#check @G2Num.Cert5c.stmt_S5_schur5
#check @G2Num.Cert5c.stmt_S6_angles5
#check @G2Num.Cert5c.stmt_S5_eigs3
#check @G2Num.Cert5c.stmt_S10_classes4
#check @G2Num.Cert5c.stmt_S11_pairs5
#check @G2Num.Cert5c.stmt_S13_c74
#check @G2Num.Cert5c.stmt_S14_parity3
