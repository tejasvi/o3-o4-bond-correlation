/-
G2NumX.CertStmts16 (statements only; the offer of 2026-11-28): two parts of S10 (stmt_S10_classes4, G2NumX.CertStmts13
26949a10) stated for S10 carries both as named hypotheses.
- stmt_S10_blockPair: BlockFacts (G2Num.CertStmts5c l.163) for one pair of classes, from each class's cut data (alf holds
  ⟨v̂_{l+1}, u⟩ at t, ‖u‖ ≤ nutf, ‖U - u‖ ≤ dB) and the S6 facts at t: V Vᵀ against P_V costs efB = ef(1 + ef)/(1 - ef) (Gram
  deviation ef), P_V against P_Φ (Φ = φ2, φ3, φ4) costs thB (block angle), the dB terms the rest.
- stmt_S10_horiz: the horizontal classes (types t, h, bb; core class (typOf ty, posOf ty i) with L1 = s.1[p], LE = rt_τ ⊙ s.1[p]):
  enclosed cut vectors x1, xE; one positive multiple of the model L¹ = T^i b and Lᴱ = RKhalf τ chain_i within (dy, RdY) ‖x1‖ (plus
  ed, dRy at p = II + 1); the fuzz of ũ at ψ = σ0 φ1 within nfzh (norm) and tfzh (against σ_{l+1} φ_{l+2}), plus etah at
  p = II + 1 (the radii of dataFOf and devOf).
-/
import G2NumX.CertStmts15b

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- **S10, block pair**: the core's FB of two classes X, Y (cut products alf_X alf_Y at t, nutf, dB) is a lower bound of the
block Σ_{l=2,4,3} ⟨φ_l, U_X⟩ ⟨φ_l, U_Y⟩, at every t of the interval with λ4 > 0, from S6's Gram deviation and block angle -/
def stmt_S10_blockPair : Prop :=
  ∀ iv : IvData, HypC2 iv → angleOk iv = true → ∀ t, InI iv t → 0 < lam 4 (J0F iv + t) 4 →
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q →
    (∀ y ∈ Submodule.span ℝ (Set.range ![phi 4 (J0F iv + t) 2, phi 4 (J0F iv + t) 3, phi 4 (J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 4))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖) →
    ∀ (fX fY : Array TM) (uX uY UX UY : Lp ℝ 2 (mu3 4)) (nX nY dX dY : ℤ),
      (∀ l < 3, TMMemAt fX[l]! t ⟪vhatL iv (l + 1) t, uX⟫_ℝ) → (∀ l < 3, TMMemAt fY[l]! t ⟪vhatL iv (l + 1) t, uY⟫_ℝ) →
      ‖uX‖ ≤ (nX : ℝ) / 2 ^ Q → ‖uY‖ ≤ (nY : ℝ) / 2 ^ Q → ‖UX - uX‖ ≤ (dX : ℝ) / 2 ^ Q → ‖UY - uY‖ ≤ (dY : ℝ) / 2 ^ Q →
      ((TM.lower (ctxOf iv) (TM.mul (ctxOf iv) fX[0]! fY[0]! + TM.mul (ctxOf iv) fX[1]! fY[1]! +
            TM.mul (ctxOf iv) fX[2]! fY[2]!) -
          (umul (umul (efBOf iv + thBOf iv) nX) nY + umul dX (nY + dY) + umul dY nX) : ℤ) : ℝ) / 2 ^ Q ≤
        ⟪phi 4 (J0F iv + t) 2, UX⟫_ℝ * ⟪phi 4 (J0F iv + t) 2, UY⟫_ℝ +
          ⟪phi 4 (J0F iv + t) 4, UX⟫_ℝ * ⟪phi 4 (J0F iv + t) 4, UY⟫_ℝ +
          ⟪phi 4 (J0F iv + t) 3, UX⟫_ℝ * ⟪phi 4 (J0F iv + t) 3, UY⟫_ℝ

/-- **S10, horizontal classes**: for a horizontal type ty and a distance i (core class position p = posOf ty i), enclosures
φ1, φE of the class vectors s.1[p] and rt_τ ⊙ s.1[p] and one μ > 0 with μ L¹ and μ Lᴱ within the core's radii of the embedded
cut vectors x1, xE at t, and the fuzz of uT at σ0 φ1 between the model and the cut pair within dataFOf's nfz, tfz and etad -/
def stmt_S10_horiz : Prop :=
  ∀ iv : IvData, HypC2 iv → XOK iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s →
    ∀ data0 : Array CData, data0Of iv s = some data0 → ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
    ∀ t, InI iv t → ∀ (ty : EType) (i : ℕ), typOf ty < 3 →
    ∃ (φ1 φE : ℝ → ℕ → ℝ) (μ : ℝ),
      VT.Encl (G2Num.L5.hQ iv) s.1[posOf ty i]! (nSt iv) φ1 ∧
      VT.Encl (G2Num.L5.hQ iv) (vdm (ctxOf iv) (rtOf iv)[typOf ty]! s.1[posOf ty i]!) (nSt iv) φE ∧ 0 < μ ∧
      ‖μ • L1 4 (J0F iv + t) ty i - embS 4 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤
        ((dyOf iv s data0 + (if posOf ty i = II + 1 then edOf iv s data0 else 0) : ℤ) : ℝ) / 2 ^ Q *
          ‖vecAt (nSt iv) φ1 t‖ ∧
      ‖μ • LE 4 (J0F iv + t) ty i - embS 4 (stE iv) (vecAt (nSt iv) φE t)‖ ≤
        ((RdYOf iv s data0 + (if posOf ty i = II + 1 then dRyOf iv s data0 av amv else 0) : ℤ) : ℝ) / 2 ^ Q *
          ‖vecAt (nSt iv) φ1 t‖ ∧
      ‖uT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (L1 4 (J0F iv + t) ty i) (LE 4 (J0F iv + t) ty i) -
          uT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (embS 4 (stE iv) (vecAt (nSt iv) φ1 t))
            (embS 4 (stE iv) (vecAt (nSt iv) φE t))‖ ≤
        ((nfzhOf iv s data0 + (if posOf ty i = II + 1 then etahOf iv s data0 av amv else 0) : ℤ) : ℝ) / 2 ^ Q ∧
      ∀ l < 3, |⟪sigF iv (l + 1) t • phi 4 (J0F iv + t) (l + 2),
          uT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (L1 4 (J0F iv + t) ty i) (LE 4 (J0F iv + t) ty i) -
            uT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (embS 4 (stE iv) (vecAt (nSt iv) φ1 t))
              (embS 4 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ| ≤
        ((tfzhOf iv s data0 + (if posOf ty i = II + 1 then etahOf iv s data0 av amv else 0) : ℤ) : ℝ) / 2 ^ Q

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S10_blockPair
#check @G2Num.Cert5c.stmt_S10_horiz
