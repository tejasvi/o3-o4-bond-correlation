/- generated from G2SJ.Spec3h c77fb0b9 (re-pointed to the fixed core; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.Spec3h (statements only; the ruling 2026-11-28 on the sweep's (c), GapCond): the text of G2SJ.Spec3g
4cbdcf64 (cited, unchanged) with the extended fail-safe conjunct. The single-mode Davis-Kahan steps of S6 need the gap of frame
l measured from the true eigenvalue λ_l (GapCond_SJ), which the core's gap (measured from the Rayleigh quotients) gives only
with a check: gapCondOkR (G2SJ.StageGC3, over the staged values) enters the restaged rerun core as one more conjunct
(G2SJ.Stage3rx, RC.checkIntervalCX, ok := verdictOfCFX), and the cascade hypothesis becomes XOK_SJ iv := extraOkOf_SJx iv =
true with extraOkOf_SJx := extraOkOf_SJ && gapCondOk_SJ. M0 is the one-way bridge of the extended core: ok = true gives the
staged verdict verdictOfB and XOK_SJ (G2SJ.BridgeR3x.M0_holds); stmt_cert_SJ3 is over RC.checkIntervalCX. Every other
statement is the text of Spec3g, which follows.
G2SJ.Spec3g (statements only): Spec3f ccb0362d, accepted, with M0 and the per-core statement re-pointed at the restaged core
: stmt_M0 and stmt_cert_SJ3 are over RC.checkIntervalC of G2SJ.Stage3r, the small-J rerun core (ok :=
verdictOfCF, the staged verdict computed once per stage), in place of the monolithic checkInterval of G2Num.PilotSmallJ3c, which
checks neither sepOk_SJ nor L ≤ 59: over it M0 would be false and the assembly vacuous. M0 now holds by construction
(G2SJ.BridgeR3.M0_holds). Every other statement is the text of G2SJ.Spec3f, over the stage functions of G2SJ.Stage3,
G2SJ.Stage3b and G2SJ.Stage3c; G2SJ.Stage3r computes the same values (G2SJ.BridgeR3: denseCol, the stage-2 values, verdictOfC).
Spec3f was: Spec3e 5220dfdb, accepted, over the staged verdict of G2SJ.Stage3c (verdictOfC = verdictOfB and
the fail-safe conjunct extraOkOf_SJ: sepOk_SJ, rr_k + lam5 < TM.lower ρ_k for k < 4, and L ≤ 59's sweep of the
small-J stages 3 and 7-10). XOK_SJ iv := extraOkOf_SJ iv = true enters the cascade forms of S3, S5 (schur4), S6 (angles4),
S5_eigs, S10, S11, S13 and S14; M0 concludes verdictOfC (by construction for the
restaged core); stmt_cert_SJ3 no longer takes L ≤ 59 as a hypothesis (it follows from the verdict), so it is 
per-core statement for the small-J core c word for word.
Spec3e was: Spec3d dbd2ba81 with the mirror of the rulings D4 (G2NumX.CertStmts11 b865a305,
stmt_S6_angles4) and D5 (G2NumX.CertStmts12 be88a4d3, stmt_S5_schur4), in op form; the assembly uses them.
- D4: θ_l = thDK_l + thTr_l. The core keeps θ_l and thTr_l (R6.theta, R6.thTr; G2SJ.Stage3 unchanged), so thTrOf = thTr and
  thDKOf = θ - thTr, and θ = thDK + thTr holds by ring. φS is the l-th deflation eigenvector of the op-mode vertically truncated
  compression P_L S0v P_L, S0v = K^{1/2} V_L K^{1/2} on the invariant subspace with the vertical labels ≤ L (G2S4a.Trunc7 vertC,
  Lv = L), and not of P_L S0 P_L: the small-J core's frame and its Davis-Kahan half rest on the matrix of that compression
  (MOp3 with Lv = L), and its thTr = c/(llo - τ) + schur half carries the vertical tail eps_v to the full eigenvector φ_{l+1}.
- D5: at every t of the interval, with s = c₊⁵ e^{-κ t}: s ‖Q_L S0 P_L‖ ≤ cQs and s ‖Q_L S0 Q_L‖ ≤ τ_s for the full S0 (the
  op-mode constants cQ, τ∞ bound the full T, G2S4a.Trunc4 norm_QL_Top_PL_le_op, norm_QL_Top_QL_le_op; cQs also takes
  √((λ1sup + eps_v) τ_s), which bounds ‖P_L S0 P_L‖ through the compression plus the vertical tail), and llo_k ≤
  s λ_k(P_L S0v P_L), the core's compression (lamT_k = ρ_k ± (Temple + eps_v + cQ2/(ρlo_k - τ_s))).
Spec3d was: Spec3c 55a382a2 with the mirror of strip defects D1-D3, G2NumX.CertStmts10 7a8c6f8d:
TMMemAt, ClassFacts2 (D2, D3), stmt_S5_schur3 (D2), stmt_S6_angles3 (D1), stmt_S10_classes3, stmt_S11_pairs4; c₊ in place of
cR. Spec3c is Spec3b 1758944c, accepted, with: stage 2 staged (G2SJ.Stage3b, approved for the restaged cores),
the dense-column statement S0c for S2, the FlipFacts provider stmt_flip_SJ3 in the assembly, and _s, _etav for two unused
binders. Spec3b is the revision of the first version 9b1bbde2) after the review 2026-11-28:
S12 at the core's thresholds mthC with ClassVecFacts, S11 with c.mth = mthC, S10 also concluding ClassVecFacts and IterFacts,
S14 with FlipFacts (the agreed strip forms of G2NumX.CertS8bStmts d4529fde and CertStmts5e l.80), and the data condition
iv.L ≤ 59 in HypSJ, decided per certified interval in the link (the target stmt_cert_SJ3). The cert_of_verdict skeleton of the small-J core c, N = 3;
small-J skeleton, the plan sec 8). One statement per stage of the staged core G2SJ.Stage3 (whose stage
functions are meant to be the restaged core's, so that M0 holds by construction), over the model objects of the
assembly targets are fixed: G2Num.L7 Faithful and Checklist, through per-core statement for the small-J core c
(G2Num.LinkS3c.stmt_cert_of_verdict_smallJ3c, LinkStmtsS3c ca0ee2c6; to be re-pointed at the staged core's checkInterval once
the authors generates it). Layout of the core-5c skeleton (G2Num.CertStmts5c 8a450925); the changes, each with its reason:
- op mode: X~(t) = c₊⁵ e^{-κ t} MOp3 (J0 + t) with the vertical labels at most L (Lv = L), on the states of buildStruct3V L L;
- c₊ = max (cwQ/2^Q) 0: the families carry the clamped square roots of the scaled weights, so S0 holds for every sign of cwQ,
  which the core does not check; c₊ > 0 is concluded in S3 from the gap check (the item "sign conditions on constants");
- stage "data size" is in setupOkR (DataOKS3 has no sizes), so no statement reads past a size the core did not check;
- S0b: applyK only at the orders the builders compute (PT: 0-2 at J0; BL: 3 over I), and the third-order Taylor form of the
  quadratic form, used by S2;
- S1 also exports mu_k, r0_k and den0_k at t = 0 (the inputs of pointMinMax);
- S2 is pointMinMax's bound; S3, S5 and S6 assume orderOkOf (frame k meets eigenvalue k + 1 only through it);
- II = iv.II (posOf).
-/
import G2SJ.Stage3cy
import G2SJ.Stage3ry
import G2SJ.Stage3rxy
import G2Num.L5StmtsS3c

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-! ### the stage records of an interval, and the named values the statements use -/

def s0Of (iv : IvData) : R0 := setupS iv
def s1Of (iv : IvData) : R1 := frameS (s0Of iv)
def pmOf (iv : IvData) : R2 := pointSt (s0Of iv) (s1Of iv)
def lam5Of (iv : IvData) : Int := (pmOf iv).lam5
def s3Of (iv : IvData) : R3 := gapsS (s0Of iv) (s1Of iv) (lam5Of iv)
def tcOf (iv : IvData) : TC := truncS (s0Of iv)
def s5Of (iv : IvData) : R5 := schurS (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv)
def s6Of (iv : IvData) : R6 := anglesS (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv)
def s7Of (iv : IvData) : R7 := boundS (s0Of iv)
def itOf (iv : IvData) : Option ItSt := iterS (s0Of iv) (s6Of iv) (s7Of iv)
def data0Of (iv : IvData) (s : ItSt) : Option (Array CData) := data0S (s0Of iv) (s1Of iv) (s6Of iv) (s7Of iv) s
def s10Of (iv : IvData) (s : ItSt) (data0 : Array CData) : R10 :=
  classTruncS (s0Of iv) (tcOf iv) (s5Of iv) (s6Of iv) (s7Of iv) s data0
def deepFoldOf (iv : IvData) (s : ItSt) (data0 : Array CData) : Option (Int × Int × Int) :=
  deepFoldS (s5Of iv) (s6Of iv) (s10Of iv s data0) data0
def dataFOf (iv : IvData) (s : ItSt) (data0 : Array CData) (etav av amv : Int) : Array CData :=
  dataFS (s0Of iv) (s5Of iv) (s6Of iv) (s10Of iv s data0) data0 etav av amv

def setupOk (iv : IvData) : Bool := setupOkR iv (s0Of iv)
def frameOk (iv : IvData) : Bool := frameOkR (s0Of iv) (s1Of iv)
def pointOk (iv : IvData) : Bool := (pmOf iv).ok
def gapsOk (iv : IvData) : Bool := gapsOkR (s3Of iv)
def truncOk (iv : IvData) : Bool := (tcOf iv).ok
def schurOk1 (iv : IvData) : Bool := schurOk1R (lam5Of iv) (s5Of iv)
def schurOk2 (iv : IvData) : Bool := schurOk2R (s5Of iv)
def orderOkOf (iv : IvData) : Bool := (s5Of iv).orderOk
def angleOk (iv : IvData) : Bool := angleOkR (s6Of iv)

def ctxOf (iv : IvData) : Ctx := (s0Of iv).c
def frRho (iv : IvData) (k : ℕ) : TM := (s1Of iv).rhos[k]!
def frDen (iv : IvData) (k : ℕ) : TM := (s1Of iv).dens[k]!
def frRk (iv : IvData) (k : ℕ) : Int := (s1Of iv).rkh[k]!
def frMu (iv : IvData) (k : ℕ) : Int := (s1Of iv).mus[k]!
def frR0 (iv : IvData) (k : ℕ) : Int := (s1Of iv).r0s[k]!
def frDen0 (iv : IvData) (k : ℕ) : Int := (s1Of iv).den0s[k]!
def denloOf (iv : IvData) (k : ℕ) : Int := (s3Of iv).denlo[k]!
def gapOf (iv : IvData) (k : ℕ) : Int := (s3Of iv).gaps[k]!
def lamTOf (iv : IvData) (k : ℕ) : TM := (s5Of iv).lamT[k]!
def lam5fullOf (iv : IvData) : Int := (s5Of iv).lam5full
def efOf (iv : IvData) : Int := (s6Of iv).ef
def thetaOf (iv : IvData) (k : ℕ) : Int := (s6Of iv).theta[k]!
def thBOf (iv : IvData) : Int := (s6Of iv).thB
def efBOf (iv : IvData) : Int := (s6Of iv).efB
def parOf (iv : IvData) : Int := parS (s0Of iv) (s6Of iv)
def cQsOf (iv : IvData) : Int := (s5Of iv).cQs
def tausOf (iv : IvData) : Int := (s5Of iv).taus
def lloOf (iv : IvData) (k : ℕ) : Int := (s5Of iv).llo[k]!
/-- D4: the transfer half thTr_l of θ_l (the core's R6.thTr) and the Davis-Kahan half thDK_l = θ_l - thTr_l -/
def thTrOf (iv : IvData) (k : ℕ) : Int := (s6Of iv).thTr[k]!
def thDKOf (iv : IvData) (k : ℕ) : Int := thetaOf iv k - thTrOf iv k

/-! ### the model objects (model 3, op mode) -/

/-- the cut states of the check's structure (buildStruct3V L L) and their order -/
def nSt (iv : IvData) : ℕ := (s0Of iv).cf.nS
def stE (iv : IvData) (i : Fin (nSt iv)) : Fin 3 → ℕ :=
  ![(s0Of iv).SL.ts[i.val]!, (s0Of iv).SL.hs[i.val]!, (s0Of iv).SL.bs[i.val]!]

/-- the scale c, its positive part c₊ (what the families carry), and the shift κ -/
def cR (iv : IvData) : ℝ := (iv.cwQ : ℝ) / 2 ^ Q
def cP (iv : IvData) : ℝ := max (cR iv) 0
def kapR (iv : IvData) : ℝ := (iv.kapQ : ℝ) / 2 ^ Q

/-- the vertical weights of a kind at J (A: the T–M bond, T_X; B: the M–B bond, T_Y) -/
def wA (k : Kind) (J : ℝ) : ℕ → ℝ :=
  match k with
  | .S => fun a => kConc 3 a J
  | .TX => fun a => deriv (kConc 3 a) J
  | .TY => fun a => kConc 3 a J
  | .TXY => fun a => deriv (kConc 3 a) J
def wB (k : Kind) (J : ℝ) : ℕ → ℝ :=
  match k with
  | .S => fun a => kConc 3 a J
  | .TX => fun a => kConc 3 a J
  | .TY => fun a => deriv (kConc 3 a) J
  | .TXY => fun a => deriv (kConc 3 a) J

/-- the scaled shifted family of a kind, op mode: X~(t) = c₊⁵ e^{-κ t} MOp3 (J0 + t) with Lv = L -/
def Xtil (iv : IvData) (k : Kind) (t : ℝ) : Matrix (Fin (nSt iv)) (Fin (nSt iv)) ℝ :=
  (cP iv ^ 5 * Real.exp (-(kapR iv * t))) •
    MOp3 sixjR three0R (J0S3 iv + t) iv.L iv.L (wA k (J0S3 iv + t)) (wB k (J0S3 iv + t)) (stE iv)

/-- the order-n derivative of the family of kind S at t (entrywise) -/
def XD (iv : IvData) (n : ℕ) (t : ℝ) : Matrix (Fin (nSt iv)) (Fin (nSt iv)) ℝ :=
  fun i j => iteratedDeriv n (fun s => Xtil iv .S s i j) t

open Classical in
/-- eigenvalues (0-based, decreasing) of a symmetric matrix; 0 otherwise -/
def eigR {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : ℝ :=
  if h : (Matrix.toEuclideanLin A).IsSymmetric ∧ k < m then h.1.eigenvalues finrank_euclideanSpace_fin ⟨k, h.2⟩ else 0

/-- t in the interval: |t| 2^Q ≤ hQ -/
def InI (iv : IvData) (t : ℝ) : Prop := |t| * 2 ^ Q ≤ ((s0Of iv).hq : ℝ)

/-- a vector Taylor model encloses the vector function φ (n entries) on |t| 2^Q ≤ h (core-5c VT.Encl, copied: the small-J
core has no VT soundness module yet) -/
def VTEncl (h : ℤ) (v : VT) (n : ℕ) (φ : ℝ → ℕ → ℝ) : Prop :=
  ∃ α0 α1 α2 : ℕ → ℝ, v.c0.Mem n α0 ∧ v.c1.Mem n α1 ∧ v.c2.Mem n α2 ∧
    ∀ t : ℝ, |t| * 2 ^ Q ≤ h → ∃ ρ : ℕ → ℝ, v.R.Mem n ρ ∧ ∀ i < n, φ t i = α0 i + α1 i * t + α2 i * t ^ 2 + ρ i * t ^ 3

/-- the frame vector v_k(t) = (V0 + t V1 + t² V2)/2^P -/
def vFr (iv : IvData) (k : ℕ) (t : ℝ) : Fin (nSt iv) → ℝ := fun i =>
  (((((s0Of iv).V[k]!)[0]!)[i.val]! : ℝ) + ((((s0Of iv).V[k]!)[1]!)[i.val]! : ℝ) * t +
    ((((s0Of iv).V[k]!)[2]!)[i.val]! : ℝ) * t ^ 2) / 2 ^ P

def dotR {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ i, x i * y i
def normR {m : ℕ} (x : Fin m → ℝ) : ℝ := Real.sqrt (dotR x x)

/-- the Rayleigh quotient of the frame vector -/
def rhoR (iv : IvData) (k : ℕ) (t : ℝ) : ℝ := dotR (vFr iv k t) ((Xtil iv .S t).mulVec (vFr iv k t)) / dotR (vFr iv k t) (vFr iv k t)

/-- the polynomial of a point Taylor model (TM.midTM) -/
def midPoly (f : TM) (t : ℝ) : ℝ :=
  (TM.mid f.a0 : ℝ) / 2 ^ Q + (TM.mid f.a1 : ℝ) / 2 ^ Q * t + (TM.mid f.a2 : ℝ) / 2 ^ Q * t ^ 2 + (TM.mid f.R : ℝ) / 2 ^ Q * t ^ 3

/-- the normalized frame vector and its image in L² -/
def vhat (iv : IvData) (l : ℕ) (t : ℝ) : Fin (nSt iv) → ℝ := fun i => vFr iv l t i / normR (vFr iv l t)
def vhatL (iv : IvData) (l : ℕ) (t : ℝ) : Lp ℝ 2 (mu3 3) := embS3 (stE iv) (WithLp.toLp 2 (vhat iv l t))

/-- the orientation of φ_{l+1} matching the frame: the sign of ⟨v̂_l, φ_{l+1}⟩ -/
def sgnR (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
def sigF (iv : IvData) (l : ℕ) (t : ℝ) : ℝ := sgnR ⟪vhatL iv l t, phi 3 (J0S3 iv + t) (l + 1)⟫_ℝ

/-- the common hypotheses of a small-J interval: the data hypothesis, the recoupling identity, the setup stages, and the data
condition L ≤ 59 (L5.3 needs L ≤ 63; the core does not check it; all 231 small-J intervals meet it, scan) -/
def HypSJ (iv : IvData) : Prop := DataOKS3 iv ∧ (∀ L, hRecoupling3 sixjR three0R L) ∧ setupOk iv = true ∧ iv.L ≤ 59

/-- the stage "gap condition" of the extended rerun core at the staged values (G2SJ.StageGC3) -/
def gapCondOk_SJ (iv : IvData) : Bool := gapCondOkR (s0Of iv) (s3Of iv) (s5Of iv)

/-- the extended fail-safe conjunct: sepOk_SJ and L ≤ 59 (extraOkOf_SJ of G2SJ.Stage3c) and the gap condition -/
def extraOkOf_SJx (iv : IvData) : Bool := extraOkOf_SJ iv && gapCondOk_SJ iv

/-- the Davis-Kahan gap conditions of S6, the gaps measured from λ_l: lamT_l holds λ_l (S5) and the compressed eigenvalue μ_l
(S3), so gap_l is at most the distance of λ_l from every other compressed eigenvalue (the small-J form of the strip's GapCond,
G2S4a.Cert, CertS6d); gapCondOk_SJ decides it (G2SJ.BridgeR3x.gapCond_of) -/
def GapCond_SJ (iv : IvData) : Prop :=
  ∀ l < 4, (0 < l → gapOf iv l ≤ TM.lower (ctxOf iv) (lamTOf iv (l - 1) - lamTOf iv l)) ∧
    (l < 3 → gapOf iv l ≤ TM.lower (ctxOf iv) (lamTOf iv l - lamTOf iv (l + 1))) ∧
    (l = 3 → gapOf iv 3 ≤ lloOf iv 3 - lam5fullOf iv)

/-- the cascade hypothesis of the extended fail-safe conjunct (sepOk_SJ, L ≤ 59 and the gap condition) -/
def XOK_SJ (iv : IvData) : Prop := extraOkOf_SJx iv = true

/-- (a) the Taylor model f holds the value x at t: x = α0 + α1 t + α2 t² + ρ t³ with α0 ∈ a0, α1 ∈ a1, α2 ∈ a2 and ρ ∈ R
(scale 2^Q, as in TM.Encl; D2: addball widens a0 only, so a value carried by an addball'd model is stated at each t) -/
def TMMemAt (f : TM) (t x : ℝ) : Prop :=
  ∃ α0 α1 α2 ρ : ℝ, f.a0.Mem α0 ∧ f.a1.Mem α1 ∧ f.a2.Mem α2 ∧ f.R.Mem ρ ∧ x = α0 + α1 * t + α2 * t ^ 2 + ρ * t ^ 3

/-! ### M0: the mirror (by construction for the restaged core) -/

/-- **M0**: an interval certified by the extended rerun core (RC.checkIntervalCX of G2SJ.Stage3rx) passes the staged verdict
verdictOfB and the extended fail-safe conjunct (the one-way bridge, G2SJ.BridgeR3x.M0_holds) -/
def stmt_M0 : Prop := ∀ iv : IvData, (RC.checkIntervalCX iv).ok = true → verdictOfB iv = true ∧ XOK_SJ iv

/-! ### S0: the operator families (L4.4 vtmv, L5.2 applyK, L5.3 assembled factors at Lv = L) -/

/-- **S0a** vtmv encloses the action of the families of its kinds on every enclosed vector polynomial -/
def stmt_S0_vtmv : Prop :=
  ∀ iv : IvData, HypSJ iv → ∀ (kinds : Array Kind) (v : VT) (φ : ℝ → ℕ → ℝ), VTEncl (s0Of iv).hq v (nSt iv) φ →
    ∀ q < kinds.size, VTEncl (s0Of iv).hq ((vtmv (s0Of iv).c (s0Of iv).PT (s0Of iv).BL kinds v).1[q]!) (nSt iv)
      (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil iv kinds[q]! t ⟨i, h⟩ j * φ t j.val else 0)

/-- **S0b** (for S2) the family of kind S is symmetric; applyK encloses its derivatives at the orders the builders compute
(PT: orders 0-2 at t = 0; BL: order 3 at every t of the interval) on every vector of an interval box; and each quadratic form
has the third-order Taylor form on the interval -/
def stmt_S0_applyK : Prop :=
  ∀ iv : IvData, HypSJ iv →
    (∀ (t : ℝ) (i j : Fin (nSt iv)), Xtil iv .S t i j = Xtil iv .S t j i) ∧
    (∀ (x : IVec) (y : ℕ → ℝ), x.Mem (nSt iv) y → ∀ n ≤ 2,
      ((applyK (s0Of iv).PT x #[Kind.S] #[n]).1[0]!)[0]!.Mem (nSt iv)
        (fun i => if h : i < nSt iv then ∑ j : Fin (nSt iv), XD iv n 0 ⟨i, h⟩ j * y j.val else 0)) ∧
    (∀ (x : IVec) (y : ℕ → ℝ), x.Mem (nSt iv) y → ∀ τ, InI iv τ →
      ((applyK (s0Of iv).BL x #[Kind.S] #[3]).1[0]!)[0]!.Mem (nSt iv)
        (fun i => if h : i < nSt iv then ∑ j : Fin (nSt iv), XD iv 3 τ ⟨i, h⟩ j * y j.val else 0)) ∧
    ∀ t, InI iv t → ∀ x : Fin (nSt iv) → ℝ, ∃ τ, InI iv τ ∧
      dotR x ((Xtil iv .S t).mulVec x) = dotR x ((XD iv 0 0).mulVec x) + t * dotR x ((XD iv 1 0).mulVec x) +
        t ^ 2 / 2 * dotR x ((XD iv 2 0).mulVec x) + t ^ 3 / 6 * dotR x ((XD iv 3 τ).mulVec x)

/-- **S0c** (for S2) the dense symmetric half of stage 2: column s of denseCol encloses, at scale 2^P, the entries (s + i0, s) of
the order-0 and order-1 derivatives at t = 0 of the family of kind S (G2S4a.LimbCol.zaCol_encl with the factor data of L5.3) -/
def stmt_S0_dense : Prop :=
  ∀ iv : IvData, HypSJ iv → ∀ s < nSt iv,
    (denseCol (s0Of iv) s).1.Mem (nSt iv - s)
        (fun i0 => if h : s + i0 < nSt iv ∧ s < nSt iv then XD iv 0 0 ⟨s + i0, h.1⟩ ⟨s, h.2⟩ else 0) ∧
      (denseCol (s0Of iv) s).2.Mem (nSt iv - s)
        (fun i0 => if h : s + i0 < nSt iv ∧ s < nSt iv then XD iv 1 0 ⟨s + i0, h.1⟩ ⟨s, h.2⟩ else 0)

/-! ### S1: frame -/

/-- **S1** the frame norms, the Rayleigh quotients and the residuals; at t = 0 also the shift mu_k, the residual bound r0_k
and the lower end den0_k of |p_k|² (p_k = v_k(0)), the inputs of pointMinMax -/
def stmt_S1_frame : Prop :=
  ∀ iv : IvData, HypSJ iv → frameOk iv = true → ∀ k < 4,
    TM.Encl (s0Of iv).hq (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t)) ∧
    TM.Encl (s0Of iv).hq (frRho iv k) (rhoR iv k) ∧
    (∀ t, InI iv t →
      normR (fun i => (Xtil iv .S t).mulVec (vFr iv k t) i - midPoly (TM.midTM (frRho iv k)) t * vFr iv k t i) ≤
        (frRk iv k : ℝ) / 2 ^ Q) ∧
    normR (fun i => (Xtil iv .S 0).mulVec (vFr iv k 0) i - (frMu iv k : ℝ) / 2 ^ Q * vFr iv k 0 i) ≤ (frR0 iv k : ℝ) / 2 ^ Q ∧
    (frDen0 iv k : ℝ) / 2 ^ Q ≤ dotR (vFr iv k 0) (vFr iv k 0)

/-! ### S2: λ5 -/

/-- **S2** λ5 of the truncated family by pointMinMax: min-max on the complement of the frame at J0, the rank-m Eckart-Young
enclosures (Weyl in Frobenius form, low-rank Ostrowski), the frame angles th0_k, and the row sums of Qc T1 Qc, T2 and T3 -/
def stmt_S2_lam5 : Prop :=
  ∀ iv : IvData, HypSJ iv → frameOk iv = true → pointOk iv = true → ∀ t, InI iv t →
    eigR (Xtil iv .S t) 4 ≤ (lam5Of iv : ℝ) / 2 ^ Q

/-! ### S3: gaps -/

/-- **S3** c₊ > 0, and each frame vector localizes its eigenvalue (Temple), separated from the others by its gap; frame k meets
eigenvalue k through the order check (orderOkOf; the lamT radii are nonnegative by S4's eps_v bound and schurOk1) -/
def stmt_S3_gaps : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → frameOk iv = true → pointOk iv = true → gapsOk iv = true → truncOk iv = true →
    schurOk1 iv = true → orderOkOf iv = true →
    0 < cP iv ∧ ∀ k < 4, ∀ t, InI iv t →
      |eigR (Xtil iv .S t) k - rhoR iv k t| ≤
          ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q)) ∧
        ∀ j < nSt iv, j ≠ k → (gapOf iv k : ℝ) / 2 ^ Q ≤ |eigR (Xtil iv .S t) j - rhoR iv k t|

/-! ### S5: the Schur transfer to the full operator (S4 = L5.4 op mode, G2Num.L5StmtsS3c) -/

/-- **S5** (revised, D2) λ1..λ4 of S0 held by lamT at each t of the interval (TMMemAt), λ5 below lam5full (scaled by
c₊⁵ e^{-κ t}) -/
def stmt_S5_schur3 : Prop :=
  ∀ iv : IvData, HypSJ iv → frameOk iv = true → pointOk iv = true → gapsOk iv = true → truncOk iv = true →
    schurOk1 iv = true → schurOk2 iv = true → orderOkOf iv = true →
    (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1))) ∧
    ∀ t, InI iv t → cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q

/-- the op-mode vertically truncated S0: K^{1/2} V_L K^{1/2} on the invariant subspace, vertical labels ≤ L (G2S4a.Trunc7) -/
def S0v (iv : IvData) (J : ℝ) : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3) :=
  (Khalf 3 J ∘L mop (mu3 3) (vertC 3 iv.L (fun a => kConc 3 a J) (fun a => kConc 3 a J)) ∘L Khalf 3 J) ∘L PH 3

/-- **S5** (revised, D5, op form): stmt_S5_schur3 and, at every t of the interval with s = c₊⁵ e^{-κ t}, s ‖Q_L S0 P_L‖ ≤ cQs,
s ‖Q_L S0 Q_L‖ ≤ τ_s and llo_k ≤ s λ_k(P_L S0v P_L) (the op-mode compression) for k < 4 -/
def stmt_S5_schur4 : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → frameOk iv = true → pointOk iv = true → gapsOk iv = true → truncOk iv = true →
    schurOk1 iv = true → schurOk2 iv = true → orderOkOf iv = true →
    (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1))) ∧
    (∀ t, InI iv t → cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q) ∧
    ∀ t, InI iv t →
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
      ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤
        cP iv ^ 5 * Real.exp (-(kapR iv * t)) * dLam (PL 3 iv.L ∘L S0v iv (J0S3 iv + t) ∘L PL 3 iv.L) k

/-! ### S6: frame Gram deviation, single-mode angles, block angle (op form) -/

/-- **S6** (revised, D1) the Gram deviation of the normalized frame, the angle of each frame vector to its eigenvector, the
block angle, and the sine form of the single-mode angles, ‖v̂_l - ⟨φ_{l+1}, v̂_l⟩ φ_{l+1}‖ ≤ θ_l -/
def stmt_S6_angles3 : Prop :=
  ∀ iv : IvData, HypSJ iv → frameOk iv = true → pointOk iv = true → gapsOk iv = true → truncOk iv = true →
    schurOk1 iv = true → schurOk2 iv = true → orderOkOf iv = true → angleOk iv = true → ∀ t, InI iv t →
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q ∧
    (∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 3 (J0S3 iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    (∀ y ∈ Submodule.span ℝ (Set.range ![phi 3 (J0S3 iv + t) 2, phi 3 (J0S3 iv + t) 3, phi 3 (J0S3 iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 3))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖) ∧
    ∀ l < 4, ‖vhatL iv l t - ⟪phi 3 (J0S3 iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q

/-- **S6** (revised, D4, op form): stmt_S6_angles3 and, for each l < 4 with φS the l-th deflation eigenvector of the op-mode
compression P_L S0v P_L, the sine bounds ‖v̂_l - ⟨φS, v̂_l⟩ φS‖ ≤ thDK_l and ‖φS - ⟨φ_{l+1}, φS⟩ φ_{l+1}‖ ≤ thTr_l -/
def stmt_S6_angles4 : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → frameOk iv = true → pointOk iv = true → gapsOk iv = true → truncOk iv = true →
    schurOk1 iv = true → schurOk2 iv = true → orderOkOf iv = true → angleOk iv = true → ∀ t, InI iv t →
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q ∧
    (∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 3 (J0S3 iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    (∀ y ∈ Submodule.span ℝ (Set.range ![phi 3 (J0S3 iv + t) 2, phi 3 (J0S3 iv + t) 3, phi 3 (J0S3 iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 3))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖) ∧
    (∀ l < 4, ‖vhatL iv l t - ⟪phi 3 (J0S3 iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q) ∧
    ∀ l < 4,
      let φS := dPhi (PL 3 iv.L ∘L S0v iv (J0S3 iv + t) ∘L PL 3 iv.L) l
      ‖vhatL iv l t - ⟪φS, vhatL iv l t⟫_ℝ • φS‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q ∧
        ‖φS - ⟪phi 3 (J0S3 iv + t) (l + 1), φS⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤ (thTrOf iv l : ℝ) / 2 ^ Q

/-! ### S10: the class data of the full model (S7 boundary vector and rate diagonals, S8 iteration, S9 classes inside) -/

/-- the core's class type of an edge type, and the data position of (type, distance), II = iv.II -/
def typOf : EType → ℕ
  | .t => 0 | .h => 1 | .bb => 2 | .a => 3 | .b => 4
def posOf (iv : IvData) (ty : EType) (i : ℕ) : ℕ := min (pos ty i) (iv.II + 1)


/-- (b) the class data of the full model at every type and distance: al holds its value at each t (TMMemAt), with the
orientation factor sigF iv 0 t of φ1 (D3: uTil is odd in φ1, whose orientation is chosen) -/
def ClassFacts2 (iv : IvData) (dataF : Array CData) : Prop :=
  ∀ t, InI iv t → ∀ (ty : EType) (i : ℕ),
    let d := findCOf dataF (typOf ty) (posOf iv ty i)
    (∀ l < 3, TMMemAt d.al[l]! t (sigF iv 0 t * sigF iv (l + 1) t * ahat 3 (J0S3 iv + t) ty i (l + 2))) ∧
    ‖uTil 3 (J0S3 iv + t) ty i‖ ≤ (d.nut : ℝ) / 2 ^ Q ∧
    ‖epsL 3 (J0S3 iv + t) ty i‖ ≤ (d.neps : ℝ) / 2 ^ Q ∧
    ‖Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) ty i)‖ ≤ (d.q5 : ℝ) / 2 ^ Q

/-- the block form of F(0) for opposite pairs (the core's FB) -/
def BlockFacts (iv : IvData) (dataF : Array CData) : Prop :=
  ∀ t, InI iv t → ∀ (tyX tyY : EType) (iX iY : ℕ), side tyX * side tyY < 0 →
    let dX := findCOf dataF (typOf tyX) (posOf iv tyX iX)
    let dY := findCOf dataF (typOf tyY) (posOf iv tyY iY)
    let c := ctxOf iv
    let FBs := TM.mul c dX.alf[0]! dY.alf[0]! + TM.mul c dX.alf[1]! dY.alf[1]! + TM.mul c dX.alf[2]! dY.alf[2]!
    ((TM.lower c FBs - (umul (umul (efBOf iv + thBOf iv) dX.nutf) dY.nutf + umul dX.dB (dY.nutf + dY.dB) + umul dY.dB dX.nutf) :
        ℤ) : ℝ) / 2 ^ Q ≤
      ahat 3 (J0S3 iv + t) tyX iX 2 * ahat 3 (J0S3 iv + t) tyY iY 2 + ahat 3 (J0S3 iv + t) tyX iX 4 * ahat 3 (J0S3 iv + t) tyY iY 4 +
        ahat 3 (J0S3 iv + t) tyX iX 3 * ahat 3 (J0S3 iv + t) tyY iY 3

/-- the core's dominance threshold of a pair: the m of pairS for the classes of its two edges -/
def mthC (iv : IvData) (_s : ItSt) (dataF : Array CData) (d : PairD) : ℕ :=
  (pairS (ctxOf iv) (s6Of iv) (findCOf dataF (typOf d.tyL) (posOf iv d.tyL d.iL))
    (findCOf dataF (typOf d.tyR) (posOf iv d.tyR d.iR))).m

/-- a function enclosed by a vector Taylor model, at t, as a vector of the cut-state space -/
def vecAt (n : ℕ) (φ : ℝ → ℕ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => φ t i.val)

/-- **ClassVecFacts** (stage 10): at every t of the interval, the vectors L1, LE of every final class enclose functions which,
embedded, lie within the core's deviation radii devS of one common positive multiple of the model vectors L1, LE of every edge
type and distance the class stands for -/
def ClassVecFacts (iv : IvData) (s : ItSt) (data0 dataF : Array CData) (_etav av amv : Int) : Prop :=
  ∀ t, InI iv t → ∀ k < dataF.size, ∀ (ty : EType) (i : ℕ), typOf ty = dataF[k]!.typ → posOf iv ty i = dataF[k]!.pos →
    ∃ (μ : ℝ) (φ1 φE : ℝ → ℕ → ℝ), 0 < μ ∧ VTEncl (s0Of iv).hq dataF[k]!.L1 (nSt iv) φ1 ∧
      VTEncl (s0Of iv).hq dataF[k]!.LE (nSt iv) φE ∧
      ‖μ • L1 3 (J0S3 iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤
        ((devS (s0Of iv) (s5Of iv) (s10Of iv s data0) dataF av amv k).1 : ℝ) / 2 ^ Q ∧
      ‖μ • LE 3 (J0S3 iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φE t)‖ ≤
        ((devS (s0Of iv) (s5Of iv) (s10Of iv s data0) dataF av amv k).2 : ℝ) / 2 ^ Q

/-- **IterFacts** (stages 8 and 10): at every t of the interval and for every number of steps i, a positive multiple of T^i b lies
within the core's relative radius (dy, plus ed at the last position II + 1, which stands for every i ≥ II + 1) of the embedded
function enclosed by the iterate s.1[min i (II + 1)] -/
def IterFacts (iv : IvData) (s : ItSt) (data0 : Array CData) : Prop :=
  ∀ t, InI iv t → ∀ i : ℕ, ∃ (μ : ℝ) (φ : ℝ → ℕ → ℝ), 0 < μ ∧ VTEncl (s0Of iv).hq s.1[min i (iv.II + 1)]! (nSt iv) φ ∧
    ‖μ • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)) - embS3 (stE iv) (vecAt (nSt iv) φ t)‖ ≤
      (((s10Of iv s data0).dy + (if iv.II + 1 ≤ i then (s10Of iv s data0).ed else 0) : ℤ) : ℝ) / 2 ^ Q * ‖vecAt (nSt iv) φ t‖

/-- **FlipFacts** (the structure): the flip array of the check's states is a permutation of the cut states that realizes flipL -/
def FlipFacts (iv : IvData) : Prop :=
  (s0Of iv).st.flip.size = nSt iv ∧ (∀ i < nSt iv, (s0Of iv).st.flip[i]! < nSt iv) ∧
    ∀ y : EuclideanSpace ℝ (Fin (nSt iv)), flipL 3 (embS3 (stE iv) y) =
      embS3 (stE iv) (WithLp.toLp 2 (fun i => if h : (s0Of iv).st.flip[i.val]! < nSt iv then y ⟨_, h⟩ else 0))

/-- the FlipFacts provider (a structure lemma about the flip array of buildStructV; main routes its proof with strip
FlipFacts) -/
def stmt_flip_SJ3 : Prop := ∀ iv : IvData, HypSJ iv → FlipFacts iv

/-- **S10** (revised): the class data of the full model, scalar (ClassFacts2, BlockFacts) and vector (ClassVecFacts,
IterFacts) -/
def stmt_S10_classes3 : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → verdictOfB iv = true → ∀ s : ItSt, itOf iv = some s → ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassFacts2 iv (dataFOf iv s data0 etav av amv) ∧ BlockFacts iv (dataFOf iv s data0 etav av amv) ∧
        ClassVecFacts iv s data0 (dataFOf iv s data0 etav av amv) etav av amv ∧ IterFacts iv s data0

/-! ### S11-S14 and the assembly -/

/-- **S11** (revised, over the class facts of D2 and D3) (C3)-(C5): signs, coefficients, pair lower bounds and the dominance loop give the certified reals of the pairs, with the
core's thresholds (c.mth = mthC) -/
def stmt_S11_pairs4 : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → verdictOfB iv = true → ∀ s : ItSt, itOf iv = some s → ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassFacts2 iv (dataFOf iv s data0 etav av amv) → BlockFacts iv (dataFOf iv s data0 etav av amv) →
      ∀ J ∈ Set.Icc (J0S3 iv - hS3 iv) (J0S3 iv + hS3 iv), ∃ c : CertR,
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
        (∀ d : PairD, c.mth d = mthC iv s (dataFOf iv s data0 etav av amv) d)

/-- **S12** (C6) at the core's thresholds mthC (the core evaluates (C6) only for the class pairs of its pair loop with m > 0, at
the steps below m), from the class vectors (ClassVecFacts) -/
def stmt_S12_c6 : Prop :=
  ∀ iv : IvData, HypSJ iv → verdictOfB iv = true → ∀ s : ItSt, itOf iv = some s →
    ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassVecFacts iv s data0 (dataFOf iv s data0 etav av amv) etav av amv →
      ∀ J ∈ Set.Icc (J0S3 iv - hS3 iv) (J0S3 iv + hS3 iv), ∃ det : PairD → ℝ,
        (∀ d : PairD, d.valid → d.m < mthC iv s (dataFOf iv s data0 etav av amv) d → det d ≤ pDet 3 J d) ∧
        (∀ d : PairD, d.valid → d.m < mthC iv s (dataFOf iv s data0 etav av amv) d → 0 < det d)

/-- **S13** (C7): the same-column determinants are positive -/
def stmt_S13_c7 : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → verdictOfB iv = true → ∀ J ∈ Set.Icc (J0S3 iv - hS3 iv) (J0S3 iv + hS3 iv),
    ∀ i i' : ℕ, 0 < c7det 3 J i i'

/-- **S14** (C1 parity): φ3 is odd under the flip with a margin (the flip array realizes flipL, FlipFacts) -/
def stmt_S14_parity : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → FlipFacts iv → verdictOfB iv = true → ∀ J ∈ Set.Icc (J0S3 iv - hS3 iv) (J0S3 iv + hS3 iv),
    ⟪phi 3 J 3, flipL 3 (phi 3 J 3)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) ∧
      (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) < 1

/-- **S5'** the eigenvalue reals of the certificate: gaps, convexity and λ2²/(λ1 λ4) from S5 and the verdict -/
def stmt_S5_eigs : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → verdictOfB iv = true → ∀ J ∈ Set.Icc (J0S3 iv - hS3 iv) (J0S3 iv + hS3 iv),
    ∃ d12 d23 d34 d45 conv x22 : ℝ,
      d12 ≤ lam 3 J 1 - lam 3 J 2 ∧ d23 ≤ lam 3 J 2 - lam 3 J 3 ∧ d34 ≤ lam 3 J 3 - lam 3 J 4 ∧ d45 ≤ lam 3 J 4 - lam 3 J 5 ∧
      conv ≤ lam 3 J 2 + lam 3 J 4 - 2 * lam 3 J 3 ∧ lam 3 J 2 ^ 2 / (lam 3 J 1 * lam 3 J 4) ≤ x22 ∧
      0 < d12 ∧ 0 < d23 ∧ 0 < d34 ∧ 0 < d45 ∧ 0 < conv ∧ x22 < 1

/-- the L5 forms of S4 (rows, G2Num.L5StmtsS3c e5dbc1f8), taken whole -/
def stmt_S4_L5 : Prop :=
  G2Num.L5S3.stmt_bessel_kS3 ∧ G2Num.L5S3.stmt_bessel_rS3 ∧ G2Num.L5S3.stmt_bessel_J0S3 ∧ G2Num.L5S3.stmt_ksS3 ∧
    G2Num.L5S3.stmt_epsVS3 ∧ G2Num.L5S3.stmt_dTXS3 ∧ G2Num.L5S3.stmt_dTXYS3 ∧ G2Num.L5S3.stmt_tauInfS3 ∧ G2Num.L5S3.stmt_cQS3 ∧
    G2Num.L5S3.stmt_QbS3 ∧ G2Num.L5S3.stmt_RQbS3 ∧ G2Num.L5S3.stmt_rQS3

/-- per-core statement for the small-J core c (G2Num.LinkS3c.stmt_cert_of_verdict_smallJ3c), over the report of the
extended rerun core RC.checkIntervalCX in place of the monolithic checkInterval; the data
condition L ≤ 59 is part of the verdict (extraOkOf_SJ) -/
def stmt_cert_SJ3 : Prop :=
  ∀ iv : IvData, (RC.checkIntervalCX iv).ok = true → DataOKS3 iv → (∀ L, hRecoupling3 sixjR three0R L) →
    0 < J0S3 iv - hS3 iv ∧
    ∀ J ∈ Set.Icc (J0S3 iv - hS3 iv) (J0S3 iv + hS3 iv), ∃ (c : CertR) (m0 : ℕ), Faithful 3 J c ∧ Checklist c m0

/-- **assembly**: the stage facts give the per-core statement under the data condition (fixed targets Faithful, Checklist) -/
def stmt_assembly3 : Prop :=
  stmt_M0 → stmt_S0_vtmv → stmt_S0_applyK → stmt_S0_dense → stmt_flip_SJ3 → stmt_S1_frame → stmt_S2_lam5 → stmt_S3_gaps → stmt_S4_L5 → stmt_S5_schur4 →
    stmt_S6_angles4 → stmt_S10_classes3 → stmt_S11_pairs4 → stmt_S12_c6 → stmt_S13_c7 → stmt_S14_parity → stmt_S5_eigs →
    stmt_cert_SJ3

end G2Num.CertSJ3Y
