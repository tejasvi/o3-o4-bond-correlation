/- generated from G2SJ.MStmt4b a36ab087 -/
/-
G2SJ.MStmt4b (statements only, the small-J core c, N = 3): the frame names of the 5c skeleton G2Num.CertStmts5c
(8a450925, l.60-71 and l.92-106) in the transported small-J world G2Num.CertSJ3N.M (over mirror G2Num.CertS3c, opened),
for frozen S1 proof G2Num.S3S1Frame (the frozen set): vFr, dotR, normR, rhoR, midPoly and the 5c forms of
stmt_S0_vtmv and stmt_S1_frame, the text of the 5c skeleton with hQ -> L5S.hQs.
-/
import G2Num.SJ3N.L5S0r3

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory G2Num.CertS3c
open scoped InnerProductSpace

/-- the frame vector v_k(t) = (V0 + t V1 + t² V2)/2^P -/
def vFr (iv : IvData) (k : ℕ) (t : ℝ) : Fin (nSt iv) → ℝ := fun i =>
  (((((VOf iv)[k]!)[0]!)[i.val]! : ℝ) + ((((VOf iv)[k]!)[1]!)[i.val]! : ℝ) * t + ((((VOf iv)[k]!)[2]!)[i.val]! : ℝ) * t ^ 2) / 2 ^ P

def dotR {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ i, x i * y i
def normR {m : ℕ} (x : Fin m → ℝ) : ℝ := Real.sqrt (dotR x x)

/-- the Rayleigh quotient of the frame vector -/
def rhoR (iv : IvData) (k : ℕ) (t : ℝ) : ℝ := dotR (vFr iv k t) ((Xtil3 iv .S t).mulVec (vFr iv k t)) / dotR (vFr iv k t) (vFr iv k t)

/-- the polynomial of a point Taylor model (TM.midTM) -/
def midPoly (f : TM) (t : ℝ) : ℝ :=
  (TM.mid f.a0 : ℝ) / 2 ^ Q + (TM.mid f.a1 : ℝ) / 2 ^ Q * t + (TM.mid f.a2 : ℝ) / 2 ^ Q * t ^ 2 + (TM.mid f.R : ℝ) / 2 ^ Q * t ^ 3

/-- S0 (5c form): vtmv encloses X~ of its kinds on enclosed vector polynomials -/
def stmt_S0_vtmv : Prop :=
  ∀ iv : IvData, HypC3 iv → ∀ (kinds : Array Kind) (v : VT) (φ : ℝ → ℕ → ℝ), VT.Encl (G2Num.L5S3.hQs3 iv) v (nSt iv) φ →
    ∀ q < kinds.size, VT.Encl (G2Num.L5S3.hQs3 iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds v).1[q]!) (nSt iv)
      (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil3 iv kinds[q]! t ⟨i, h⟩ j * φ t j.val else 0)

/-- S1 (5c form): the frame norms, the Rayleigh quotients and the residuals -/
def stmt_S1_frame : Prop :=
  ∀ iv : IvData, HypC3 iv → frameOk iv = true → ∀ k < 4,
    TM.Encl (G2Num.L5S3.hQs3 iv) (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t)) ∧
    TM.Encl (G2Num.L5S3.hQs3 iv) (frRho iv k) (rhoR iv k) ∧
    ∀ t, InI iv t →
      normR (fun i => (Xtil3 iv .S t).mulVec (vFr iv k t) i - midPoly (TM.midTM (frRho iv k)) t * vFr iv k t i) ≤
        (frRk iv k : ℝ) / 2 ^ Q

end G2Num.CertSJ3N.M
