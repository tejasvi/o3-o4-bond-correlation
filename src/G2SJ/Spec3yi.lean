/-
G2SJ.Spec3yi (the small-J cert skeleton, N = 3, over the fixed core G2Num.CertSJ3Y; route (A), the N = 3 mirror
of G2SJ.Spec4i 799ee5a3;. Spec3y stays as generated; this file
imports it and restates the two op-mode statements that named the compression P_L S0v P_L over the eigen-objects of the
matrix family X~(t) = c₊⁵ e^{-κ t} MOp3 (J0 + t) (Lv = L), the strip's coordinate form:
- eigvecR: the unit eigenvectors of a symmetric matrix, Mathlib's eigenvector basis in the order of eigR (decreasing);
- phiS iv l t := embS3 of eigvecR (X~(t)) l, the compressed eigenvector of the op-mode family;
- stmt_S5_schur4i: stmt_S5_schur4 with its last conjunct llo_k ≤ s λ_k(P_L S0v P_L) replaced by llo_k ≤ eig_k(X~) ≤ lhi_k;
- stmt_S6_angles4i: stmt_S6_angles4 with φS := phiS iv l t in place of dPhi (P_L S0v P_L) l;
- stmt_assembly3i: stmt_assembly3 over the two restated statements, same target stmt_cert_SJ3.
Why (as for N = 4): dLam and dPhi of P_L S0v P_L are its eigen-pairs only when P_L S0v P_L is positive (GoodOp), which needs
the truncated vertical weight vertC ≥ 0 (ktail(J, L) ≤ e^{-J}); the core does not check that. X~ is s times the matrix of
P_L S0v P_L in the basis e_s, so on a positive compression the two forms agree; the target stmt_cert_SJ3 (Faithful, Checklist)
reads only the eigen-pairs of the full operator S0 (GoodOp without condition), and the consumers of S5/S6 (S10, S11, S13,
S14) use the compression only through these inequalities. Spec3y names S0v only in stmt_S5_schur4 and stmt_S6_angles4.
-/
import G2SJ.Spec3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

open Classical in
/-- the unit eigenvectors of a symmetric matrix: Mathlib's eigenvector basis, in the order of eigR (decreasing eigenvalues);
0 otherwise -/
def eigvecR {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  if h : (Matrix.toEuclideanLin A).IsSymmetric ∧ k < m then h.1.eigenvectorBasis finrank_euclideanSpace_fin ⟨k, h.2⟩ else 0

/-- the compressed eigenvector of the op-mode family: embS3 of the l-th unit eigenvector of X~(t) -/
def phiS (iv : IvData) (l : ℕ) (t : ℝ) : Lp ℝ 2 (mu3 3) := embS3 (stE iv) (eigvecR (Xtil iv .S t) l)

/-- **S5** (route A): stmt_S5_schur4 with the eigenvalues of X~ in place of those of P_L S0v P_L: lamT_k holds s λ_{k+1},
s λ_5 ≤ lam5full, s ‖Q_L S0 P_L‖ ≤ cQs, s ‖Q_L S0 Q_L‖ ≤ τ_s, and llo_k ≤ eig_k(X~) ≤ lhi_k for k < 4 -/
def stmt_S5_schur4i : Prop :=
  ∀ iv : IvData, HypSJ iv → XOK_SJ iv → frameOk iv = true → pointOk iv = true → gapsOk iv = true → truncOk iv = true →
    schurOk1 iv = true → schurOk2 iv = true → orderOkOf iv = true →
    (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1))) ∧
    (∀ t, InI iv t → cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q) ∧
    ∀ t, InI iv t →
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
      ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ eigR (Xtil iv .S t) k ∧
        eigR (Xtil iv .S t) k ≤ (((s5Of iv).lhi[k]! : ℤ) : ℝ) / 2 ^ Q

/-- **S6** (route A): stmt_S6_angles4 with φS := phiS iv l t, the l-th unit eigenvector of X~(t) in L² -/
def stmt_S6_angles4i : Prop :=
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
      ‖vhatL iv l t - ⟪phiS iv l t, vhatL iv l t⟫_ℝ • phiS iv l t‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q ∧
        ‖phiS iv l t - ⟪phi 3 (J0S3 iv + t) (l + 1), phiS iv l t⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤
          (thTrOf iv l : ℝ) / 2 ^ Q

/-- **assembly** (route A): the stage facts, with S5 and S6 in their matrix forms, give the per-core statement -/
def stmt_assembly3i : Prop :=
  stmt_M0 → stmt_S0_vtmv → stmt_S0_applyK → stmt_S0_dense → stmt_flip_SJ3 → stmt_S1_frame → stmt_S2_lam5 → stmt_S3_gaps →
    stmt_S4_L5 → stmt_S5_schur4i → stmt_S6_angles4i → stmt_S10_classes3 → stmt_S11_pairs4 → stmt_S12_c6 → stmt_S13_c7 →
    stmt_S14_parity → stmt_S5_eigs → stmt_cert_SJ3

end G2Num.CertSJ3Y
