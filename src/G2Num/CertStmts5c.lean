/-
G2Num.CertStmts5c (statements only; the cert_of_verdict skeleton for core 5c, model 4; the ask 2026-11-28). One statement per stage
of checkInterval, over the staged mirror G2Num.CertMirror5c/5cb/5cc (every quantity the verdict computes has a name there) and the
model objects of the authors. The operator family of the core is X~(t) = c⁵ e^{-κ t} MOp4 (J0 + t) (c = cwQ/2^Q, κ = kapQ/2^Q, the
weights of the kind: S = (k, k), TX = (k', k), TY = (k, k'), TXY = (k', k')) on the cut states in the order stRep L; t ∈ [-h, h]
is |t| 2^Q ≤ hQ. The stage statements chain: S0 (families, L4.4 + L5.2 + L5.3) → S1 frame → S2 λ5 → S3 gaps → S5 Schur (S4 =
L5.4) → S6 angles → S10 class data of the full model (S7-S9 inside) → S11 (C3)-(C5), S12 (C6), S13 (C7), S14 (C1 parity) →
assembly; M0 relates the mirror to checkInterval. Internal predicates between adjacent stages may be refined by their owners with
the approval; the assembly targets (G2Num.L7 Faithful and Checklist) are fixed.
-/
import G2Num.CertMirror5cc
import G2Num.LinkStmts5c
import G2Num.VTSound5c

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-! ### the model objects (model 4) -/

/-- the cut states of level L and their enumeration (the order of the replay structure) -/
def nSt (iv : IvData) : ℕ := nAdm iv.L
def stE (iv : IvData) : Fin (nSt iv) → Fin 3 → ℕ := stRep iv.L

/-- the scale c and the shift κ of the operator family -/
def cR (iv : IvData) : ℝ := (iv.cwQ : ℝ) / 2 ^ Q
def kapR (iv : IvData) : ℝ := (iv.kapQ : ℝ) / 2 ^ Q

/-- the vertical weights of a kind at J -/
def wA (k : Kind) (J : ℝ) : ℕ → ℝ :=
  match k with
  | .S => fun a => kConc 4 a J
  | .TX => fun a => deriv (kConc 4 a) J
  | .TY => fun a => kConc 4 a J
  | .TXY => fun a => deriv (kConc 4 a) J
def wB (k : Kind) (J : ℝ) : ℕ → ℝ :=
  match k with
  | .S => fun a => kConc 4 a J
  | .TX => fun a => kConc 4 a J
  | .TY => fun a => deriv (kConc 4 a) J
  | .TXY => fun a => deriv (kConc 4 a) J

/-- the scaled shifted family of a kind: X~(t) = c⁵ e^{-κ t} MOp4 (J0 + t) -/
def Xtil (iv : IvData) (k : Kind) (t : ℝ) : Matrix (Fin (nSt iv)) (Fin (nSt iv)) ℝ :=
  (cR iv ^ 5 * Real.exp (-(kapR iv * t))) •
    MOp4 sixjSqR (J0F iv + t) iv.L (2 * iv.L) (wA k (J0F iv + t)) (wB k (J0F iv + t)) (stE iv)

open Classical in
/-- eigenvalues (0-based, decreasing) of a symmetric matrix; 0 otherwise -/
def eigR {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : ℝ :=
  if h : (Matrix.toEuclideanLin A).IsSymmetric ∧ k < m then h.1.eigenvalues finrank_euclideanSpace_fin ⟨k, h.2⟩ else 0

/-- t in the interval: |t| 2^Q ≤ hQ -/
def InI (iv : IvData) (t : ℝ) : Prop := |t| * 2 ^ Q ≤ (G2Num.L5.hQ iv : ℝ)

/-- the frame vector v_k(t) = (V0 + t V1 + t² V2)/2^P -/
def vFr (iv : IvData) (k : ℕ) (t : ℝ) : Fin (nSt iv) → ℝ := fun i =>
  (((((VOf iv)[k]!)[0]!)[i.val]! : ℝ) + ((((VOf iv)[k]!)[1]!)[i.val]! : ℝ) * t + ((((VOf iv)[k]!)[2]!)[i.val]! : ℝ) * t ^ 2) / 2 ^ P

def dotR {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ i, x i * y i
def normR {m : ℕ} (x : Fin m → ℝ) : ℝ := Real.sqrt (dotR x x)

/-- the Rayleigh quotient of the frame vector -/
def rhoR (iv : IvData) (k : ℕ) (t : ℝ) : ℝ := dotR (vFr iv k t) ((Xtil iv .S t).mulVec (vFr iv k t)) / dotR (vFr iv k t) (vFr iv k t)

/-- the polynomial of a point Taylor model (TM.midTM) -/
def midPoly (f : TM) (t : ℝ) : ℝ :=
  (TM.mid f.a0 : ℝ) / 2 ^ Q + (TM.mid f.a1 : ℝ) / 2 ^ Q * t + (TM.mid f.a2 : ℝ) / 2 ^ Q * t ^ 2 + (TM.mid f.R : ℝ) / 2 ^ Q * t ^ 3

/-- the normalized frame vector and its image in L² -/
def vhat (iv : IvData) (l : ℕ) (t : ℝ) : Fin (nSt iv) → ℝ := fun i => vFr iv l t i / normR (vFr iv l t)
def vhatL (iv : IvData) (l : ℕ) (t : ℝ) : Lp ℝ 2 (mu3 4) := embS 4 (stE iv) (WithLp.toLp 2 (vhat iv l t))

/-- the orientation of φ_{l+1} matching the frame: the sign of ⟨v̂_l, φ_{l+1}⟩ -/
def sgnR (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
def sigF (iv : IvData) (l : ℕ) (t : ℝ) : ℝ := sgnR ⟪vhatL iv l t, phi 4 (J0F iv + t) (l + 1)⟫_ℝ

/-- the common hypotheses of a model-4 interval -/
def HypC (iv : IvData) : Prop := iv.model = 4 ∧ DataOK iv ∧ (∀ L, hRecoupling4 sixjSqR L) ∧ setupOk iv = true

/-! ### M0: the mirror -/

/-- **M0** (mirror lemma): a certified interval passes every stage check of the staged mirror -/
def stmt_M0 : Prop := ∀ iv : IvData, (checkInterval iv).ok = true → verdictOf iv = true

/-! ### S0: the operator families (L4.4 vtmv, L5.2 applyK, L5.3 assembled factors) -/

/-- vtmv encloses the action of the families of its kinds on every enclosed vector polynomial -/
def stmt_S0_vtmv : Prop :=
  ∀ iv : IvData, HypC iv → ∀ (kinds : Array Kind) (v : VT) (φ : ℝ → ℕ → ℝ), VT.Encl (G2Num.L5.hQ iv) v (nSt iv) φ →
    ∀ q < kinds.size, VT.Encl (G2Num.L5.hQ iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds v).1[q]!) (nSt iv)
      (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil iv kinds[q]! t ⟨i, h⟩ j * φ t j.val else 0)

/-! ### S1: frame -/

/-- the frame norms, the Rayleigh quotients and the residuals -/
def stmt_S1_frame : Prop :=
  ∀ iv : IvData, HypC iv → frameOk iv = true → ∀ k < 4,
    TM.Encl (G2Num.L5.hQ iv) (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t)) ∧
    TM.Encl (G2Num.L5.hQ iv) (frRho iv k) (rhoR iv k) ∧
    ∀ t, InI iv t →
      normR (fun i => (Xtil iv .S t).mulVec (vFr iv k t) i - midPoly (TM.midTM (frRho iv k)) t * vFr iv k t i) ≤
        (frRk iv k : ℝ) / 2 ^ Q

/-! ### S2: λ5 -/

/-- λ5 of the truncated family by Eckart-Young (lam5Frob) -/
def stmt_S2_lam5 : Prop :=
  ∀ iv : IvData, HypC iv → frameOk iv = true → ∀ t, InI iv t → eigR (Xtil iv .S t) 4 ≤ (lam5Of iv : ℝ) / 2 ^ Q

/-! ### S3: gaps -/

/-- each frame vector localizes one eigenvalue (Temple), separated from the others by its gap -/
def stmt_S3_gaps : Prop :=
  ∀ iv : IvData, HypC iv → frameOk iv = true → gapsOk iv = true → ∀ k < 4, ∀ t, InI iv t →
    |eigR (Xtil iv .S t) k - rhoR iv k t| ≤
        ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q)) ∧
      ∀ j < nSt iv, j ≠ k → (gapOf iv k : ℝ) / 2 ^ Q ≤ |eigR (Xtil iv .S t) j - rhoR iv k t|

/-! ### S5: the Schur transfer to the full operator (S4 = L5.4: truncation constants and the CT grid) -/

/-- λ1..λ4 of S0 in the TM enclosures lamT, λ5 below lam5full (scaled by c⁵ e^{-κ t}) -/
def stmt_S5_schur : Prop :=
  ∀ iv : IvData, HypC iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true →
    (∀ k < 4, TM.Encl (G2Num.L5.hQ iv) (lamTOf iv k)
      (fun t => cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) (k + 1))) ∧
    ∀ t, InI iv t → cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q

/-! ### S6: frame Gram deviation, single-mode angles, block angle -/

def stmt_S6_angles : Prop :=
  ∀ iv : IvData, HypC iv → frameOk iv = true → gapsOk iv = true → truncOk iv = true → schurOk1 iv = true →
    schurOk2 iv = true → angleOk iv = true → ∀ t, InI iv t →
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q ∧
    (∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 4 (J0F iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    ∀ y ∈ Submodule.span ℝ (Set.range ![phi 4 (J0F iv + t) 2, phi 4 (J0F iv + t) 3, phi 4 (J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 4))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖

/-! ### S10: the class data of the full model (S7 boundary vector and rate diagonals, S8 iteration, S9 classes inside) -/

/-- the core's class type of an edge type, and the data position of (type, distance) -/
def typOf : EType → ℕ
  | .t => 0 | .h => 1 | .bb => 2 | .a => 3 | .b => 4
def posOf (ty : EType) (i : ℕ) : ℕ := min (pos ty i) (II + 1)

/-- the class data of the full model at every type and distance, from the final data of the mirror -/
def ClassFacts (iv : IvData) (dataF : Array CData) : Prop :=
  ∀ t, InI iv t → ∀ (ty : EType) (i : ℕ),
    let d := findCOf dataF (typOf ty) (posOf ty i)
    (∀ l < 3, TM.Encl (G2Num.L5.hQ iv) d.al[l]! (fun t => sigF iv (l + 1) t * ahat 4 (J0F iv + t) ty i (l + 2))) ∧
    ‖uTil 4 (J0F iv + t) ty i‖ ≤ (d.nut : ℝ) / 2 ^ Q ∧
    ‖epsL 4 (J0F iv + t) ty i‖ ≤ (d.neps : ℝ) / 2 ^ Q ∧
    ‖Q5 4 (J0F iv + t) (uTil 4 (J0F iv + t) ty i)‖ ≤ (d.q5 : ℝ) / 2 ^ Q

/-- the block form of F(0) for opposite pairs (the core's FB): the lower end of Σ_l alf_X alf_Y minus the block, Gram and
fuzz terms bounds the pair sum of modes 2, 3, 4 (the products are independent of the orientations of φ_l) -/
def BlockFacts (iv : IvData) (dataF : Array CData) : Prop :=
  ∀ t, InI iv t → ∀ (tyX tyY : EType) (iX iY : ℕ), side tyX * side tyY < 0 →
    let dX := findCOf dataF (typOf tyX) (posOf tyX iX)
    let dY := findCOf dataF (typOf tyY) (posOf tyY iY)
    let c := ctxOf iv
    let FBs := TM.mul c dX.alf[0]! dY.alf[0]! + TM.mul c dX.alf[1]! dY.alf[1]! + TM.mul c dX.alf[2]! dY.alf[2]!
    ((TM.lower c FBs - (umul (umul (efBOf iv + thBOf iv) dX.nutf) dY.nutf + umul dX.dB (dY.nutf + dY.dB) + umul dY.dB dX.nutf) :
        ℤ) : ℝ) / 2 ^ Q ≤
      ahat 4 (J0F iv + t) tyX iX 2 * ahat 4 (J0F iv + t) tyY iY 2 + ahat 4 (J0F iv + t) tyX iX 4 * ahat 4 (J0F iv + t) tyY iY 4 +
        ahat 4 (J0F iv + t) tyX iX 3 * ahat 4 (J0F iv + t) tyY iY 3

/-- **S10** (with S7-S9): the class data of the full model, every type and distance -/
def stmt_S10_classes : Prop :=
  ∀ iv : IvData, HypC iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s → ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassFacts iv (dataFOf iv s data0 etav av amv) ∧ BlockFacts iv (dataFOf iv s data0 etav av amv)

/-! ### S11-S14 and the assembly -/

/-- **S11** (C3)-(C5): signs, coefficients, pair lower bounds and the dominance loop give the certified reals of the pairs -/
def stmt_S11_pairs : Prop :=
  ∀ iv : IvData, HypC iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s → ∀ data0 : Array CData, data0Of iv s = some data0 →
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
        (∀ d : PairD, d.valid → c.mth d ≤ 1)

/-- **S12** (C6): the pairs below their threshold have a positive determinant lower bound -/
def stmt_S12_c6 : Prop :=
  ∀ iv : IvData, HypC iv → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∀ (mth : PairD → ℕ),
    (∀ d : PairD, d.valid → mth d ≤ 1) → ∃ det : PairD → ℝ,
      (∀ d : PairD, d.valid → d.m < mth d → det d ≤ pDet 4 J d) ∧ (∀ d : PairD, d.valid → d.m < mth d → 0 < det d)

/-- **S13** (C7): the same-column determinants are positive -/
def stmt_S13_c7 : Prop :=
  ∀ iv : IvData, HypC iv → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ∀ i i' : ℕ, 0 < c7det 4 J i i'

/-- **S14** (C1 parity): φ3 is odd under the flip with a margin -/
def stmt_S14_parity : Prop :=
  ∀ iv : IvData, HypC iv → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ⟪phi 4 J 3, flipL 4 (phi 4 J 3)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) ∧
      (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) < 1

/-- **S5'** the eigenvalue reals of the certificate: gaps, convexity and λ2²/(λ1 λ4) from S5 and the verdict -/
def stmt_S5_eigs : Prop :=
  ∀ iv : IvData, HypC iv → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ∃ d12 d23 d34 d45 conv x22 : ℝ,
      d12 ≤ lam 4 J 1 - lam 4 J 2 ∧ d23 ≤ lam 4 J 2 - lam 4 J 3 ∧ d34 ≤ lam 4 J 3 - lam 4 J 4 ∧ d45 ≤ lam 4 J 4 - lam 4 J 5 ∧
      conv ≤ lam 4 J 2 + lam 4 J 4 - 2 * lam 4 J 3 ∧ lam 4 J 2 ^ 2 / (lam 4 J 1 * lam 4 J 4) ≤ x22 ∧
      0 < d12 ∧ 0 < d23 ∧ 0 < d34 ∧ 0 < d45 ∧ 0 < conv ∧ x22 < 1

/-- **assembly**: the stage facts give the certificate of stmt_cert_of_verdict_5c at model 4 -/
def stmt_cert_of_verdict_5c4 : Prop :=
  ∀ iv : IvData, (checkInterval iv).ok = true → DataOK iv → (∀ L, hRecoupling4 sixjSqR L) → iv.model = 4 →
    0 < J0F iv - hF iv ∧ ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ (c : CertR) (m0 : ℕ), Faithful 4 J c ∧ Checklist c m0

end G2Num.Cert5c
