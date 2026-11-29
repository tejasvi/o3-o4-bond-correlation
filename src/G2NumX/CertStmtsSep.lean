/-
G2NumX.CertStmtsSep (statements only; the ruling of 2026-11-28 on the S3 STOP). The separation of the frames from λ5
with the Weinstein radius rr_k = frRk_k/√(denlo_k/2^Q) (rrOf), which core 5c's gapOf checks with frRk_k only; it goes into the
restaged verdicts as one fail-safe conjunct (all four frames). stmt_S3_gaps4 is stmt_S3_gaps3 (G2Num.CertStmts5e 388b7d9c l.46)
with the extra hypothesis sepOkOf iv = true.
-/
import G2Num.CertStmts5e

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory

/-- the separation check: ρ_k - rr_k > lam5 over the interval, for every frame k < 4 (scale 2^Q; the List.all form of
core 5c's gapsOk) -/
def sepOkOf (iv : IvData) : Bool :=
  (List.range' 0 4).all (fun k => decide (rrOf iv k + lam5Of iv < TM.lower (ctxOf iv) (frRho iv k)))

/-- S3 (revised): stmt_S3_gaps3 with the separation check -/
def stmt_S3_gaps4 : Prop :=
  ∀ iv : IvData, HypC2 iv → frameOk iv = true → gapsOk iv = true → orderOkOf iv = true → sepOkOf iv = true →
    ∀ k < 4, ∀ t, InI iv t →
    |eigR (Xtil iv .S t) k - rhoR iv k t| ≤
        ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q)) ∧
      ∀ j < nSt iv, j ≠ k → (gapOf iv k : ℝ) / 2 ^ Q ≤ |eigR (Xtil iv .S t) j - rhoR iv k t|

end G2Num.Cert5c

#check @G2Num.Cert5c.sepOkOf
#check @G2Num.Cert5c.stmt_S3_gaps4
