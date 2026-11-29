/- generated from G2SJ3.StmtsS10a 4d6954d7 -/
/-
G2SJ3.StmtsS10a (statements only;: the four statements that S10 over
H world (G2SJ.Spec4h, stmt_S10_classes3) carries as named hypotheses, each the text of its N = 3 strip form (
G2NumX.CertStmts14 4f7655e5, CertStmts15b dcb01fb6, CertStmts16 56b94b9d) over the small-J objects: HypSJ,
XOK_SJ, verdictOfB, c₊ (cP), J0S, VTEncl at (s0Of iv).hq, the staged records (s7Of, s10Of = classTruncS, dRyS), posOf iv, iv.II.
- stmt_S5_vertLeak_SJ3 (D8-SJ): the op-mode vertical leak behind dE's 2 cQs (the full T_X, T_Y; the cut kinds are cut at L and their
  tails dTXs enter separately).
- stmt_S5_rLeakH_SJ3 (H2-SJ): the rate-weighted leak on P_L H (the R-weighted vertical tail on P_L is at most r_max epsVs, inside
  rTf and trelA of the core, and needs no statement).
- stmt_S10_blockPair_SJ3, stmt_S10_horiz_SJ3: CertStmts16's two S10 parts; etahS is the deep term of dataFS (its let, same text).
-/
import G2SJ.Spec3y
import G2Num.SJ3N.L5S0r3

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-- the deep fuzz term of a horizontal class at the last position (dataFS's let etah, same text) -/
def etahS (s5 : R5) (t : R10) (av amv : Int) : Int :=
  umul (dRyS s5 t av amv) (SQ + t.yh + t.ed) + (SI.pt t.rTf * SI.pt s5.lhi[0]! * SI.pt t.yv / SI.pt av * SI.pt t.ed).hi

/-- **D8-SJ** (op-mode vertical leak): s ‖Q_L T_X P_L‖ ≤ cQs and s ‖Q_L T_Y P_L‖ ≤ cQs at every t of the interval, with
s = c₊⁵ e^{-κ t} as in stmt_S5_schur4 -/
def stmt_S5_vertLeak_SJ3 : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → frameOk iv = true → pointOk iv = true → gapsOk iv = true → truncOk iv = true →
    schurOk1 iv = true → schurOk2 iv = true → orderOkOf iv = true → ∀ t, InI iv t →
    cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L (TX 3 (J0S3 iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        (cQsOf iv : ℝ) / 2 ^ Q ∧
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L (TY 3 (J0S3 iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        (cQsOf iv : ℝ) / 2 ^ Q

/-- **H2-SJ** (rate-weighted leak on H): for every row τ and real bounds r_max of the rates on the labels ≤ L and r_Q of
r_l k_l^{1/2} / k_{L+1}^{1/2} above L, s ‖Q_L RT P_L‖ ≤ max(r_max, r_Q) cQs and s ‖Q_L RT Q_L P_H‖ ≤ max(r_max, r_Q) τ_s,
RT = RKhalf τ ∘ V ∘ K^{1/2} -/
def stmt_S5_rLeakH_SJ3 : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → frameOk iv = true → pointOk iv = true → gapsOk iv = true → truncOk iv = true →
    schurOk1 iv = true → schurOk2 iv = true → orderOkOf iv = true → ∀ t, InI iv t → ∀ (τ : Fin 3) (rmax rQ : ℝ),
    (∀ l, l ≤ iv.L → |rate 3 l (J0S3 iv + t)| ≤ rmax) →
    (∀ l, iv.L + 1 ≤ l → |rate 3 l (J0S3 iv + t)| * Real.sqrt (kConc 3 l (J0S3 iv + t)) ≤
      rQ * Real.sqrt (kConc 3 (iv.L + 1) (J0S3 iv + t))) →
    cP iv ^ 5 * Real.exp (-(kapR iv * t)) *
        ‖QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L Khalf 3 (J0S3 iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        max rmax rQ * ((cQsOf iv : ℝ) / 2 ^ Q) ∧
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) *
        ‖QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L Khalf 3 (J0S3 iv + t)) ∘L QL 3 iv.L ∘L PH 3‖ ≤
        max rmax rQ * ((tausOf iv : ℝ) / 2 ^ Q)

/-- **S10-SJ, block pair**: the core's FB of two classes X, Y is a lower bound of the block Σ_{l=2,4,3} ⟨φ_l, U_X⟩ ⟨φ_l, U_Y⟩,
at every t of the interval with λ4 > 0, from S6's Gram deviation and block angle -/
def stmt_S10_blockPair_SJ3 : Prop :=
  ∀ iv : IvData, HypSJ iv → angleOk iv = true → ∀ t, InI iv t → 0 < lam 3 (J0S3 iv + t) 4 →
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q →
    (∀ y ∈ Submodule.span ℝ (Set.range ![phi 3 (J0S3 iv + t) 2, phi 3 (J0S3 iv + t) 3, phi 3 (J0S3 iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 3))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖) →
    ∀ (fX fY : Array TM) (uX uY UX UY : Lp ℝ 2 (mu3 3)) (nX nY dX dY : ℤ),
      (∀ l < 3, TMMemAt fX[l]! t ⟪vhatL iv (l + 1) t, uX⟫_ℝ) → (∀ l < 3, TMMemAt fY[l]! t ⟪vhatL iv (l + 1) t, uY⟫_ℝ) →
      ‖uX‖ ≤ (nX : ℝ) / 2 ^ Q → ‖uY‖ ≤ (nY : ℝ) / 2 ^ Q → ‖UX - uX‖ ≤ (dX : ℝ) / 2 ^ Q → ‖UY - uY‖ ≤ (dY : ℝ) / 2 ^ Q →
      ((TM.lower (ctxOf iv) (TM.mul (ctxOf iv) fX[0]! fY[0]! + TM.mul (ctxOf iv) fX[1]! fY[1]! +
            TM.mul (ctxOf iv) fX[2]! fY[2]!) -
          (umul (umul (efBOf iv + thBOf iv) nX) nY + umul dX (nY + dY) + umul dY nX) : ℤ) : ℝ) / 2 ^ Q ≤
        ⟪phi 3 (J0S3 iv + t) 2, UX⟫_ℝ * ⟪phi 3 (J0S3 iv + t) 2, UY⟫_ℝ +
          ⟪phi 3 (J0S3 iv + t) 4, UX⟫_ℝ * ⟪phi 3 (J0S3 iv + t) 4, UY⟫_ℝ +
          ⟪phi 3 (J0S3 iv + t) 3, UX⟫_ℝ * ⟪phi 3 (J0S3 iv + t) 3, UY⟫_ℝ

/-- **S10-SJ, horizontal classes**: for a horizontal type ty and a distance i (core class position p = posOf iv ty i),
enclosures φ1, φE of the class vectors s.1[p] and rt_τ ⊙ s.1[p] and one μ > 0 with μ L¹ and μ Lᴱ within the core's radii of the
embedded cut vectors x1, xE at t, and the fuzz of uT at σ0 φ1 between the model and the cut pair within dataFS's nfz, tfz and
etad -/
def stmt_S10_horiz_SJ3 : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → verdictOfB iv = true → ∀ s : ItSt, itOf iv = some s →
    ∀ data0 : Array CData, data0Of iv s = some data0 → ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
    ∀ t, InI iv t → ∀ (ty : EType) (i : ℕ), typOf ty < 3 →
    ∃ (φ1 φE : ℝ → ℕ → ℝ) (μ : ℝ),
      VTEncl (s0Of iv).hq s.1[posOf iv ty i]! (nSt iv) φ1 ∧
      VTEncl (s0Of iv).hq (vdm (ctxOf iv) (s7Of iv).rt[typOf ty]! s.1[posOf iv ty i]!) (nSt iv) φE ∧ 0 < μ ∧
      ‖μ • L1 3 (J0S3 iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤
        (((s10Of iv s data0).dy + (if posOf iv ty i = iv.II + 1 then (s10Of iv s data0).ed else 0) : ℤ) : ℝ) / 2 ^ Q *
          ‖vecAt (nSt iv) φ1 t‖ ∧
      ‖μ • LE 3 (J0S3 iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φE t)‖ ≤
        (((s10Of iv s data0).RdY + (if posOf iv ty i = iv.II + 1 then dRyS (s5Of iv) (s10Of iv s data0) av amv else 0) :
          ℤ) : ℝ) / 2 ^ Q * ‖vecAt (nSt iv) φ1 t‖ ∧
      ‖uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i) -
          uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
            (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤
        (((s10Of iv s data0).nfzh +
          (if posOf iv ty i = iv.II + 1 then etahS (s5Of iv) (s10Of iv s data0) av amv else 0) : ℤ) : ℝ) / 2 ^ Q ∧
      ∀ l < 3, |⟪sigF iv (l + 1) t • phi 3 (J0S3 iv + t) (l + 2),
          uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i) -
            uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
              (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ| ≤
        (((s10Of iv s data0).tfzh +
          (if posOf iv ty i = iv.II + 1 then etahS (s5Of iv) (s10Of iv s data0) av amv else 0) : ℤ) : ℝ) / 2 ^ Q

end G2Num.CertSJ3Y

#check @G2Num.CertSJ3Y.stmt_S5_vertLeak_SJ3
#check @G2Num.CertSJ3Y.stmt_S5_rLeakH_SJ3
#check @G2Num.CertSJ3Y.stmt_S10_blockPair_SJ3
#check @G2Num.CertSJ3Y.stmt_S10_horiz_SJ3
