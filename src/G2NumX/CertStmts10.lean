/-
G2NumX.CertStmts10 (statements only; the rulings of 2026-11-28 on the S10 map): revised stage statements for
core 5c, model 4, over G2Num.CertStmts5e 388b7d9c and G2NumX.CertS8bStmts d4529fde (both unchanged).
- D2: TM.Encl fixes the Taylor coefficients before t, so it pins the t-derivatives at J0 of the enclosed function into a1 and a2,
  while addball widens only a0. A model function held by an addball'd Taylor model (ClassFacts' al, S5's lamT) is stated through
  TMMemAt, the membership of its value at one t.
- D3: uT is odd in φ and φ1 = dPhi (S0op) 0 has an unspecified orientation; the core's al holds sigF 0 · sigF (l+1) · ahat (l+2).
- D1: the Q5 bound of the class data uses the sine form of the single-mode angles.
(a) TMMemAt, (b) ClassFacts2, (c) stmt_S5_schur3, (d) stmt_S6_angles3, (e) stmt_S10_classes3, (f) stmt_S11_pairs4 (
stmt_S11_pairs3 of G2NumX.CertS8bStmts2 ceeec0f5 with ClassFacts2).
-/
import G2Num.CertStmts5e

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- (a) the Taylor model f holds the value x at t: x = α0 + α1 t + α2 t² + ρ t³ with α0 ∈ a0, α1 ∈ a1, α2 ∈ a2 and ρ ∈ R
(scale 2^Q, as in TM.Encl) -/
def TMMemAt (f : TM) (t x : ℝ) : Prop :=
  ∃ α0 α1 α2 ρ : ℝ, f.a0.Mem α0 ∧ f.a1.Mem α1 ∧ f.a2.Mem α2 ∧ f.R.Mem ρ ∧ x = α0 + α1 * t + α2 * t ^ 2 + ρ * t ^ 3

/-- (b) ClassFacts with al holding its value at the given t (TMMemAt) and the orientation factor sigF iv 0 t of φ1 -/
def ClassFacts2 (iv : IvData) (dataF : Array CData) : Prop :=
  ∀ t, InI iv t → ∀ (ty : EType) (i : ℕ),
    let d := findCOf dataF (typOf ty) (posOf ty i)
    (∀ l < 3, TMMemAt d.al[l]! t (sigF iv 0 t * sigF iv (l + 1) t * ahat 4 (J0F iv + t) ty i (l + 2))) ∧
    ‖uTil 4 (J0F iv + t) ty i‖ ≤ (d.nut : ℝ) / 2 ^ Q ∧
    ‖epsL 4 (J0F iv + t) ty i‖ ≤ (d.neps : ℝ) / 2 ^ Q ∧
    ‖Q5 4 (J0F iv + t) (uTil 4 (J0F iv + t) ty i)‖ ≤ (d.q5 : ℝ) / 2 ^ Q

/-- (c) S5 (revised): stmt_S5_schur2 with lamT holding the scaled λ_{k+1} at every t of the interval (TMMemAt) -/
def stmt_S5_schur3 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → orderOkOf iv = true →
    (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) (k + 1))) ∧
    ∀ t, InI iv t → cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q

/-- (d) S6 (revised): stmt_S6_angles2 and the sine form of the single-mode angles, ‖v̂_l - ⟨φ_{l+1}, v̂_l⟩ φ_{l+1}‖ ≤ θ_l -/
def stmt_S6_angles3 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → angleOk iv = true → orderOkOf iv = true → ∀ t, InI iv t →
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q ∧
    (∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 4 (J0F iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    (∀ y ∈ Submodule.span ℝ (Set.range ![phi 4 (J0F iv + t) 2, phi 4 (J0F iv + t) 3, phi 4 (J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 4))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖) ∧
    ∀ l < 4, ‖vhatL iv l t - ⟪phi 4 (J0F iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 4 (J0F iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q

/-- (e) S10 (revised): stmt_S10_classes2 concluding ClassFacts2 -/
def stmt_S10_classes3 : Prop :=
  ∀ iv : IvData, HypC2 iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s → ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassFacts2 iv (dataFOf iv s data0 etav av amv) ∧ BlockFacts iv (dataFOf iv s data0 etav av amv) ∧
        ClassVecFacts iv s data0 (dataFOf iv s data0 etav av amv) etav av amv ∧ IterFacts iv s data0

/-- (f) S11 (revised): stmt_S11_pairs3 with ClassFacts2 in place of ClassFacts -/
def stmt_S11_pairs4 : Prop :=
  ∀ iv : IvData, HypC2 iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s →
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

end G2Num.Cert5c

#check @G2Num.Cert5c.TMMemAt
#check @G2Num.Cert5c.ClassFacts2
#check @G2Num.Cert5c.stmt_S5_schur3
#check @G2Num.Cert5c.stmt_S6_angles3
#check @G2Num.Cert5c.stmt_S10_classes3
#check @G2Num.Cert5c.stmt_S11_pairs4
