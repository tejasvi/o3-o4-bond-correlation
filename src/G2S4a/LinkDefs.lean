/-
G2S4a.LinkDefs (post-freeze): the finite-dimensional eigenvalue link, definitions and statements.
The replay matrices of the strip cover act on coordinate vectors indexed by an enumeration `st : Fin m → Fin 3 → ℕ` of the
cut states admBox L (`IsEnum L st`). At N = 4 the matrix of T is `M4 sixjSq J L st` (replayM4 with all vertical labels,
Lv = 2L: certint6's S = D A2 A1 D); at N = 3 it is `M3 sixj three0 J L st` (replayM3 in the signed basis eS3). The link:
the deflation eigenvalues of the compression P_L S0 P_L are the eigenvalues of the matrix (Mathlib's
`LinearMap.IsSymmetric.eigenvalues` of `Matrix.toEuclideanLin`, decreasing, 0-based), so that finite certificates
(G2Num.Eigen: residual bound, min-max, Weyl) transfer to `lam N J (k+1)` through the interlacing (dLam_PL_le) and the tri-mode
Schur bound (dLam_le_schur_tri). The coordinate maps `embS`, `coordS` (`embS3`, `coordS3`) translate vectors.
The statements below are recorded as propositions (`stmt_…`) before their proofs (modules LinkGen, Link4, Link3); each is
proved there as `…_holds`. Also the named fidelity condition `hTinjH` of reading R2 (no Lean theorem uses it).
-/
import G2S4a.VecN3b

noncomputable section
open MeasureTheory Filter Topology Set Module
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

universe u

/-! ### Definitions -/

/-- the vector of E with coordinates y in the family b -/
def embE {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (b : Fin m → E)
    (y : EuclideanSpace ℝ (Fin m)) : E :=
  ∑ i, y i • b i

/-- st enumerates the cut states admBox L without repetition -/
def IsEnum (L : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ) : Prop :=
  Function.Injective st ∧ ∀ s, s ∈ admBox L ↔ ∃ i, st i = s

/-- N = 4: the replay matrix of the vertical weight (cA, cB) on the cut states, in the order st -/
def MOp4 (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (J : ℝ) (L Lv : ℕ) (cA cB : ℕ → ℝ) {m : ℕ}
    (st : Fin m → Fin 3 → ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => replayM4 sixjSq J L Lv cA cB (st i) (st j)

/-- N = 4: the replay matrix of T (all vertical labels, Lv = 2L) -/
def M4 (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (J : ℝ) (L : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  MOp4 sixjSq J L (2 * L) (fun a => kConc 4 a J) (fun a => kConc 4 a J) st

/-- coordinates on the cut states → L² (basis e_s) -/
def embS (N : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ) (y : EuclideanSpace ℝ (Fin m)) : Lp ℝ 2 (mu3 N) :=
  ∑ i, y i • eS N (st i)

/-- L² → coordinates on the cut states (basis e_s) -/
def coordS (N : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ) (x : Lp ℝ 2 (mu3 N)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => ⟪eS N (st i), x⟫_ℝ

/-- N = 3: the replay matrix of the vertical weight (cP, cQ) in the signed basis eS3, in the order st -/
def MOp3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (J : ℝ) (L Lv : ℕ) (cP cQ : ℕ → ℝ) {m : ℕ}
    (st : Fin m → Fin 3 → ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => replayM3 sixj three0 J L Lv cP cQ (st i) (st j)

/-- N = 3: the replay matrix of T (all vertical labels, Lv = 2L) -/
def M3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (J : ℝ) (L : ℕ) {m : ℕ}
    (st : Fin m → Fin 3 → ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  MOp3 sixj three0 J L (2 * L) (fun a => kConc 3 a J) (fun a => kConc 3 a J) st

/-- N = 3: coordinates → L² in the signed basis eS3 -/
def embS3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (y : EuclideanSpace ℝ (Fin m)) : Lp ℝ 2 (mu3 3) :=
  ∑ i, y i • eS3 (st i)

/-- N = 3: L² → coordinates in the signed basis eS3 -/
def coordS3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (x : Lp ℝ 2 (mu3 3)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => ⟪eS3 (st i), x⟫_ℝ

/-- the fidelity condition of reading R2 (Lean's Q5 = the paper's spectral Q_5): T has trivial kernel on H.
A named hypothesis; no Lean theorem uses it. -/
def hTinjH (N : ℕ) (J : ℝ) : Prop := ∀ x ∈ Hinv N, Top N J x = 0 → x = 0

/-! ### Statements -/

/-- generic link: a good operator that acts as the matrix M in an orthonormal family has the eigenvalues of M -/
def stmt_dLam_eq_eigenvalues : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : E →L[ℝ] E), GoodOp C →
    ∀ {m : ℕ} (b : Fin m → E), Orthonormal ℝ b → ∀ (M : Matrix (Fin m) (Fin m) ℝ),
      (∀ x, C x = ∑ i, ∑ j, (M i j * ⟪b j, x⟫_ℝ) • b i) →
      ∀ (hM : (Matrix.toEuclideanLin M).IsSymmetric) (k : ℕ) (hk : k < m),
        dLam C k = hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩

/-- N = 4: the eigenvalues of the replay matrix are the deflation eigenvalues of P_L S0 P_L -/
def stmt_dLam_PL_S0_eq_M4 : Prop :=
  ∀ (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling4 sixjSq L → ∀ (J : ℝ), 0 < J →
    ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ (hM : (Matrix.toEuclideanLin (M4 sixjSq J L st)).IsSymmetric) (k : ℕ) (hk : k < m),
        dLam (PL 4 L ∘L S0op 4 J ∘L PL 4 L) k = hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩

/-- N = 4: interlacing, the matrix eigenvalue is a lower bound of λ_{k+1} -/
def stmt_eig_M4_le_lam : Prop :=
  ∀ (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling4 sixjSq L → ∀ (J : ℝ), 0 < J →
    ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ (hM : (Matrix.toEuclideanLin (M4 sixjSq J L st)).IsSymmetric) (k : ℕ) (hk : k < m),
        hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ≤ lam 4 J (k + 1)

/-- N = 4: the tri-mode Schur bound in terms of the matrix eigenvalue -/
def stmt_lam_le_eig_M4_tri : Prop :=
  ∀ (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ), (∀ L, hRecoupling4 sixjSq L) → ∀ (J : ℝ), 0 < J →
    ∀ (L : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ (hM : (Matrix.toEuclideanLin (M4 sixjSq J L st)).IsSymmetric) (k : ℕ) (hk : k < m),
        Real.exp (2 * J) * kapQtri 4 J L < hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ →
        lam 4 J (k + 1) ≤ hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ +
          (Real.exp (2 * J) * Real.sqrt (kConc 4 0 J ^ 3 * kapQtri 4 J L)) ^ 2 /
            (hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ - Real.exp (2 * J) * kapQtri 4 J L)

/-- N = 4: the coordinate map is an isometry -/
def stmt_norm_embS : Prop :=
  ∀ (L : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st → ∀ y : EuclideanSpace ℝ (Fin m), ‖embS 4 st y‖ = ‖y‖

/-- N = 4: every x ∈ P_L H is the image of its coordinates -/
def stmt_embS_coordS : Prop :=
  ∀ (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling4 sixjSq L →
    ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ x : Lp ℝ 2 (mu3 4), x ∈ Hinv 4 → PL 4 L x = x → embS 4 st (coordS 4 st x) = x

/-- N = 4: an operator preserving H whose e_s-entries form the matrix MOp acts on P_L H through MOp -/
def stmt_PL_op_embS : Prop :=
  ∀ (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling4 sixjSq L →
    ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ (Op : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4)), (∀ y ∈ Hinv 4, Op y ∈ Hinv 4) →
      ∀ (MOp : Matrix (Fin m) (Fin m) ℝ), (∀ i j, MOp i j = ⟪eS 4 (st i), Op (eS 4 (st j))⟫_ℝ) →
      ∀ y : EuclideanSpace ℝ (Fin m), PL 4 L (Op (embS 4 st y)) = embS 4 st (Matrix.toEuclideanLin MOp y)

/-- N = 4: the compression of S0 in coordinates -/
def stmt_PL_S0_embS : Prop :=
  ∀ (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling4 sixjSq L → ∀ (J : ℝ), 0 < J →
    ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ y : EuclideanSpace ℝ (Fin m),
        PL 4 L (S0op 4 J (embS 4 st y)) = embS 4 st (Matrix.toEuclideanLin (M4 sixjSq J L st) y)

/-- N = 4: the vertically truncated replay matrix (Lv < 2L) is ε_v-close to M4 as a quadratic form -/
def stmt_abs_quad_M4v_sub_le : Prop :=
  ∀ (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling4 sixjSq L → ∀ (J : ℝ), 0 < J →
    ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st → ∀ (Lv : ℕ) (y : EuclideanSpace ℝ (Fin m)),
      |⟪Matrix.toEuclideanLin (MOp4 sixjSq J L Lv (fun a => kConc 4 a J) (fun a => kConc 4 a J) st) y, y⟫_ℝ -
        ⟪Matrix.toEuclideanLin (M4 sixjSq J L st) y, y⟫_ℝ| ≤
        kConc 4 0 J ^ 3 * (ktail 4 J Lv * (2 * Real.exp J + ktail 4 J Lv)) * ‖y‖ ^ 2

/-- N = 4: the vec-mode weight ‖e^{δΨ} K^{1/2} x‖² of x = embS y in coordinates -/
def stmt_vecWeight_embS : Prop :=
  ∀ (L : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st → ∀ (J δ : ℝ) (y : EuclideanSpace ℝ (Fin m)),
    ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, embS 4 st y⟫_ℝ ^ 2 =
      ∑ i, Real.exp (2 * δ * Psi (st i)) * kS 4 J (st i) * y i ^ 2

/-- N = 3: the eigenvalues of the replay matrix are the deflation eigenvalues of P_L S0 P_L -/
def stmt_dLam_PL_S0_eq_M3 : Prop :=
  ∀ (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling3 sixj three0 L →
    ∀ (J : ℝ), 0 < J → ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ (hM : (Matrix.toEuclideanLin (M3 sixj three0 J L st)).IsSymmetric) (k : ℕ) (hk : k < m),
        dLam (PL 3 L ∘L S0op 3 J ∘L PL 3 L) k = hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩

/-- N = 3: interlacing -/
def stmt_eig_M3_le_lam : Prop :=
  ∀ (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling3 sixj three0 L →
    ∀ (J : ℝ), 0 < J → ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ (hM : (Matrix.toEuclideanLin (M3 sixj three0 J L st)).IsSymmetric) (k : ℕ) (hk : k < m),
        hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ≤ lam 3 J (k + 1)

/-- N = 3: the tri-mode Schur bound in terms of the matrix eigenvalue -/
def stmt_lam_le_eig_M3_tri : Prop :=
  ∀ (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ), (∀ L, hRecoupling3 sixj three0 L) →
    ∀ (J : ℝ), 0 < J → ∀ (L : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ (hM : (Matrix.toEuclideanLin (M3 sixj three0 J L st)).IsSymmetric) (k : ℕ) (hk : k < m),
        Real.exp (2 * J) * kapQtri 3 J L < hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ →
        lam 3 J (k + 1) ≤ hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ +
          (Real.exp (2 * J) * Real.sqrt (kConc 3 0 J ^ 3 * kapQtri 3 J L)) ^ 2 /
            (hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ - Real.exp (2 * J) * kapQtri 3 J L)

/-- N = 3: the coordinate map is an isometry -/
def stmt_norm_embS3 : Prop :=
  ∀ (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling3 sixj three0 L →
    ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st → ∀ y : EuclideanSpace ℝ (Fin m), ‖embS3 st y‖ = ‖y‖

/-- N = 3: every x ∈ P_L H is the image of its coordinates -/
def stmt_embS3_coordS3 : Prop :=
  ∀ (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling3 sixj three0 L →
    ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ x : Lp ℝ 2 (mu3 3), x ∈ Hinv 3 → PL 3 L x = x → embS3 st (coordS3 st x) = x

/-- N = 3: an operator preserving H whose eS3-entries form the matrix MOp acts on P_L H through MOp -/
def stmt_PL_op_embS3 : Prop :=
  ∀ (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling3 sixj three0 L →
    ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)), (∀ y ∈ Hinv 3, Op y ∈ Hinv 3) →
      ∀ (MOp : Matrix (Fin m) (Fin m) ℝ), (∀ i j, MOp i j = ⟪eS3 (st i), Op (eS3 (st j))⟫_ℝ) →
      ∀ y : EuclideanSpace ℝ (Fin m), PL 3 L (Op (embS3 st y)) = embS3 st (Matrix.toEuclideanLin MOp y)

/-- N = 3: the compression of S0 in coordinates -/
def stmt_PL_S0_embS3 : Prop :=
  ∀ (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling3 sixj three0 L →
    ∀ (J : ℝ), 0 < J → ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ y : EuclideanSpace ℝ (Fin m),
        PL 3 L (S0op 3 J (embS3 st y)) = embS3 st (Matrix.toEuclideanLin (M3 sixj three0 J L st) y)

/-- N = 3: the vertically truncated replay matrix is ε_v-close to M3 as a quadratic form -/
def stmt_abs_quad_M3v_sub_le : Prop :=
  ∀ (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling3 sixj three0 L →
    ∀ (J : ℝ), 0 < J → ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st →
      ∀ (Lv : ℕ) (y : EuclideanSpace ℝ (Fin m)),
        |⟪Matrix.toEuclideanLin (MOp3 sixj three0 J L Lv (fun a => kConc 3 a J) (fun a => kConc 3 a J) st) y, y⟫_ℝ -
          ⟪Matrix.toEuclideanLin (M3 sixj three0 J L st) y, y⟫_ℝ| ≤
          kConc 3 0 J ^ 3 * (ktail 3 J Lv * (2 * Real.exp J + ktail 3 J Lv)) * ‖y‖ ^ 2

/-- N = 3: the vec-mode weight of x = embS3 y in coordinates -/
def stmt_vecWeight_embS3 : Prop :=
  ∀ (L : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st → ∀ (J δ : ℝ) (y : EuclideanSpace ℝ (Fin m)),
    ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 3 J s * ⟪eS 3 s, embS3 st y⟫_ℝ ^ 2 =
      ∑ i, Real.exp (2 * δ * Psi (st i)) * kS 3 J (st i) * y i ^ 2

end G2S4a
