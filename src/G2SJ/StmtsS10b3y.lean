/- generated from G2SJ3.StmtsS10b aa0e9791 -/
/-
G2SJ3.StmtsS10b (statements only; the ruling N4 of 2026-11-28 on S10 for the small-J side): the spectral inputs of
the small-J S10 proof in matrix form. They speak of the replay matrix X~(t) = Xtil iv .S t (op mode, vertical labels cut at L)
through its sorted eigenvalues eigR and eigenvectors eigvecR, and of φS := embS3 (eigvecR X~ l) in L², and use no operator
spectral theory of the op-mode compression P_L S0v P_L.
- stmt_S5_schur4m: stmt_S5_schur4 with its last conjunct in matrix form, llo_k ≤ eigR (X~ t) k; the conclusion is that of 
  P5.S5_main (G2Num.SJ4.CertS5H, 2026-11-28).
- stmt_S6_angles4m: stmt_S6_angles4 with φS := embS3 (eigvecR (X~ t) l) in place of the deflation eigenvector of P_L S0v P_L.
Both keep the hypothesis lists of stmt_S5_schur4 and stmt_S6_angles4.
-/
import G2SJ.Spec3y
import G2Num.SJ3N.L5S0r3

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.SM

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

open Classical in
/-- eigenvectors (0-based, in the decreasing order of eigR) of a symmetric matrix: Mathlib's eigenvector basis; 0 otherwise -/
def eigvecR {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  if h : (Matrix.toEuclideanLin A).IsSymmetric ∧ k < m then h.1.eigenvectorBasis finrank_euclideanSpace_fin ⟨k, h.2⟩ else 0

/-- **S5** (matrix form): stmt_S5_schur4 with llo_k ≤ eigR (X~ t) k in place of llo_k ≤ s λ_k(P_L S0v P_L) -/
def stmt_S5_schur4m : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → frameOk iv = true → pointOk iv = true → gapsOk iv = true → truncOk iv = true →
    schurOk1 iv = true → schurOk2 iv = true → orderOkOf iv = true →
    (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1))) ∧
    (∀ t, InI iv t → cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q) ∧
    ∀ t, InI iv t →
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
      ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ eigR (Xtil iv .S t) k

/-- **S6** (matrix form): stmt_S6_angles4 with φS := embS3 (eigvecR (X~ t) l), the l-th eigenvector of the replay matrix -/
def stmt_S6_angles4m : Prop :=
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
      let φS := embS3 (stE iv) (eigvecR (Xtil iv .S t) l)
      ‖vhatL iv l t - ⟪φS, vhatL iv l t⟫_ℝ • φS‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q ∧
        ‖φS - ⟪phi 3 (J0S3 iv + t) (l + 1), φS⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤ (thTrOf iv l : ℝ) / 2 ^ Q

end G2Num.CertSJ3Y.SM
