/-
G2NumX.CertStmts16N3 (statements only; generated from G2NumX.CertStmts16, do not edit by hand): the N = 3
forms of stmt_S10_blockPair,stmt_S10_horiz, each with HypC2 -> HypC2_3, the model objects' N argument 4 -> 3, embS 4 -> embS3, vhatL/sigF -> vhatL3/sigF3
and the name NAME -> NAME_3, S10 at N = 3). Nothing else changes.
-/
import G2Num.CertStmtsSt3F
import G2NumX.CertStmts16N3

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace


/-- **S10, horizontal classes**: for a horizontal type ty and a distance i (core class position p = posOf ty i), enclosures
φ1, φE of the class vectors s.1[p] and rt_τ ⊙ s.1[p] and one μ > 0 with μ L¹ and μ Lᴱ within the core's radii of the embedded
cut vectors x1, xE at t, and the fuzz of uT at σ0 φ1 between the model and the cut pair within dataFOf's nfz, tfz and etad -/
def stmt_S10_horiz_3F : Prop :=
  ∀ iv : IvData, HypC2_3 iv → XOKF iv → verdictOfF iv = true → ∀ s : ItSt, itOfF iv = some s →
    ∀ data0 : Array CData, data0Of iv s = some data0 → ∀ etav av amv : Int, deepFoldOfF iv s data0 = some (etav, av, amv) →
    ∀ t, InI iv t → ∀ (ty : EType) (i : ℕ), typOf ty < 3 →
    ∃ (φ1 φE : ℝ → ℕ → ℝ) (μ : ℝ),
      VT.Encl (G2Num.L5.hQ iv) s.1[posOf ty i]! (nSt iv) φ1 ∧
      VT.Encl (G2Num.L5.hQ iv) (vdm (ctxOf iv) (rtOf iv)[typOf ty]! s.1[posOf ty i]!) (nSt iv) φE ∧ 0 < μ ∧
      ‖μ • L1 3 (J0F iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤
        ((dyOfF iv s data0 + (if posOf ty i = II + 1 then edOfF iv s data0 else 0) : ℤ) : ℝ) / 2 ^ Q *
          ‖vecAt (nSt iv) φ1 t‖ ∧
      ‖μ • LE 3 (J0F iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φE t)‖ ≤
        ((RdYOfF iv s data0 + (if posOf ty i = II + 1 then dRyOfF iv s data0 av amv else 0) : ℤ) : ℝ) / 2 ^ Q *
          ‖vecAt (nSt iv) φ1 t‖ ∧
      ‖uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i) -
          uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
            (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤
        ((nfzhOfF iv s data0 + (if posOf ty i = II + 1 then etahOfF iv s data0 av amv else 0) : ℤ) : ℝ) / 2 ^ Q ∧
      ∀ l < 3, |⟪sigF3 iv (l + 1) t • phi 3 (J0F iv + t) (l + 2),
          uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i) -
            uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
              (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ| ≤
        ((tfzhOfF iv s data0 + (if posOf ty i = II + 1 then etahOfF iv s data0 av amv else 0) : ℤ) : ℝ) / 2 ^ Q

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S10_blockPair_3
#check @G2Num.Cert5c.stmt_S10_horiz_3F
