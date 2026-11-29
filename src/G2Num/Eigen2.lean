/-
G2Num.Eigen2 (library L6, part b; kernel-only): eigenvector perturbation and quadratic-form bounds.

- `perp_resolvent_bound`: if the eigenvalues λ_j (j ≠ k) of a symmetric T keep distance ≥ δ from λ_k and |λ - λ_k| ≤ δ, then
  ‖T x - λ x‖ ≥ (δ - |λ - λ_k|) ‖x‖ for every x orthogonal to the k-th eigenvector.
- `dk_component` (the form of the paper's Lemma A.1(iii)): if F y = λ y and ‖F y - T y‖ ≤ g ‖y‖, the component w of y orthogonal
  to the k-th eigenvector of T satisfies (δ - |λ - λ_k|) ‖w‖ ≤ g ‖y‖.
- `quad_rowsum` (Schur test for quadratic forms): for a symmetric real matrix M (as a function Fin m → Fin m → ℝ) with absolute
  row sums ≤ R, |Σ_ij M_ij x_i x_j| ≤ R Σ_i x_i². This is the bound behind the row sums of |X̃| in the certified strip cover.
- `quad_frobenius`: |Σ_ij M_ij x_i x_j| ≤ (Σ_ij M_ij²)^{1/2} Σ_i x_i² (the Eckart-Young step for λ5).
-/
import G2Num.Eigen

namespace G2Num.Eigen

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)

theorem perp_resolvent_bound (k : Fin n) (δ : ℝ)
    (hδ : ∀ j : Fin n, j ≠ k → δ ≤ |hT.eigenvalues hn j - hT.eigenvalues hn k|) (lam : ℝ)
    (hlam : |lam - hT.eigenvalues hn k| ≤ δ) (x : E) (hx : inner ℝ ((hT.eigenvectorBasis hn) k) x = 0) :
    (δ - |lam - hT.eigenvalues hn k|) * ‖x‖ ≤ ‖T x - lam • x‖ := by
  set d := |lam - hT.eigenvalues hn k|
  have hd0 : 0 ≤ δ - d := by linarith
  have hck : (hT.eigenvectorBasis hn).repr x k = 0 := by rw [OrthonormalBasis.repr_apply_apply]; exact hx
  have h1 : ((δ - d) * ‖x‖) ^ 2 ≤ ‖T x - lam • x‖ ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum hT hn x, norm_sq_eq_sum hT hn (T x - lam • x), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [coord_residual hT hn x lam j, mul_pow]
    by_cases hj : j = k
    · rw [hj, hck]; simp
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hjk := hδ j hj
      have tri : δ - d ≤ |hT.eigenvalues hn j - lam| := by
        have := abs_sub_abs_le_abs_sub (hT.eigenvalues hn j - hT.eigenvalues hn k) (lam - hT.eigenvalues hn k)
        have e : hT.eigenvalues hn j - hT.eigenvalues hn k - (lam - hT.eigenvalues hn k) = hT.eigenvalues hn j - lam := by ring
        rw [e] at this
        linarith
      have h2 := pow_le_pow_left₀ hd0 tri 2
      rwa [sq_abs] at h2
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).mp h1

/-- the component of y orthogonal to the unit vector b -/
noncomputable def perpPart (b y : E) : E := y - inner ℝ b y • b

theorem inner_perpPart (b y : E) (hb : ‖b‖ = 1) : inner ℝ b (perpPart b y) = 0 := by
  unfold perpPart
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hb]
  ring

theorem norm_perpPart_le (b y : E) (hb : ‖b‖ = 1) : ‖perpPart b y‖ ≤ ‖y‖ := by
  have h : ‖perpPart b y‖ ^ 2 = ‖y‖ ^ 2 - (inner ℝ b y) ^ 2 := by
    unfold perpPart
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hb,
      real_inner_comm b y, RCLike.conj_to_real]
    ring
  have h2 : ‖perpPart b y‖ ^ 2 ≤ ‖y‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg (inner ℝ b y)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).mp h2

/-- Lemma A.1(iii) form: F y = λ y, ‖F y - T y‖ ≤ g ‖y‖ ⇒ (δ - |λ - λ_k|) ‖w‖ ≤ g ‖y‖ for w = y - ⟪b_k, y⟫ b_k -/
theorem dk_component (k : Fin n) (δ g lam : ℝ)
    (hδ : ∀ j : Fin n, j ≠ k → δ ≤ |hT.eigenvalues hn j - hT.eigenvalues hn k|)
    (hlam : |lam - hT.eigenvalues hn k| ≤ δ) (F : E →ₗ[ℝ] E) (y : E) (hF : F y = lam • y)
    (hFT : ‖F y - T y‖ ≤ g * ‖y‖) :
    (δ - |lam - hT.eigenvalues hn k|) * ‖perpPart ((hT.eigenvectorBasis hn) k) y‖ ≤ g * ‖y‖ := by
  set b := (hT.eigenvectorBasis hn) k
  have hb : ‖b‖ = 1 := (hT.eigenvectorBasis hn).orthonormal.1 k
  set w := perpPart b y
  have hw : inner ℝ b w = 0 := inner_perpPart b y hb
  have hTb : T b = hT.eigenvalues hn k • b := by
    have h := hT.apply_eigenvectorBasis hn k
    rw [RCLike.ofReal_real_eq_id, id_eq] at h
    exact h
  -- T w - λ w = perpPart b (T y - F y)
  have hcoef : inner ℝ b (T y - F y) = (hT.eigenvalues hn k - lam) * inner ℝ b y := by
    rw [inner_sub_right, hF, inner_smul_right]
    have : inner ℝ b (T y) = hT.eigenvalues hn k * inner ℝ b y := by
      rw [← hT b y, hTb, inner_smul_left]; simp
    rw [this]; ring
  have key : T w - lam • w = perpPart b (T y - F y) := by
    have e1 : T w = T y - inner ℝ b y • (hT.eigenvalues hn k • b) := by
      show T (y - inner ℝ b y • b) = _
      rw [map_sub, map_smul, hTb]
    have e2 : perpPart b (T y - F y) = (T y - lam • y) - ((hT.eigenvalues hn k - lam) * inner ℝ b y) • b := by
      unfold perpPart; rw [hcoef, hF]
    rw [e1, e2]
    show T y - inner ℝ b y • (hT.eigenvalues hn k • b) - lam • (y - inner ℝ b y • b) = _
    module
  have hres := perp_resolvent_bound hT hn k δ hδ lam hlam w hw
  rw [key] at hres
  calc (δ - |lam - hT.eigenvalues hn k|) * ‖w‖ ≤ ‖perpPart b (T y - F y)‖ := hres
    _ ≤ ‖T y - F y‖ := norm_perpPart_le b _ hb
    _ = ‖F y - T y‖ := norm_sub_rev _ _
    _ ≤ g * ‖y‖ := hFT

end G2Num.Eigen

namespace G2Num.Quad

/-- Schur test: |Σ_ij M_ij x_i x_j| ≤ R Σ_i x_i² for a symmetric M with absolute row sums ≤ R -/
theorem quad_rowsum {m : ℕ} (M : Fin m → Fin m → ℝ) (hM : ∀ i j, M i j = M j i) (R : ℝ)
    (hR : ∀ i, ∑ j, |M i j| ≤ R) (x : Fin m → ℝ) :
    |∑ i, ∑ j, M i j * x i * x j| ≤ R * ∑ i, x i ^ 2 := by
  have h1 : |∑ i, ∑ j, M i j * x i * x j| ≤ ∑ i, ∑ j, |M i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← abs_mul]
    have := two_mul_le_add_sq (x i) (x j)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
  have h2 : ∑ i, ∑ j, |M i j| * ((x i ^ 2 + x j ^ 2) / 2) = ∑ i, x i ^ 2 * ∑ j, |M i j| := by
    have hs : ∑ i, ∑ j, |M i j| * x j ^ 2 = ∑ i, ∑ j, |M i j| * x i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; rw [hM j i]
    have hA : ∑ i, ∑ j, |M i j| * ((x i ^ 2 + x j ^ 2) / 2) =
        (∑ i, ∑ j, |M i j| * x i ^ 2 + ∑ i, ∑ j, |M i j| * x j ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
    have hB : ∑ i, ∑ j, |M i j| * x i ^ 2 = ∑ i, x i ^ 2 * ∑ j, |M i j| := by
      apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hA, hs, hB]; ring
  rw [h2] at h1
  refine le_trans h1 ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [mul_comm R]
  exact mul_le_mul_of_nonneg_left (hR i) (sq_nonneg _)

/-- Frobenius bound: |Σ_ij M_ij x_i x_j| ≤ (Σ_ij M_ij²)^{1/2} Σ_i x_i² -/
theorem quad_frobenius {m : ℕ} (M : Fin m → Fin m → ℝ) (x : Fin m → ℝ) :
    |∑ i, ∑ j, M i j * x i * x j| ≤ Real.sqrt (∑ i, ∑ j, M i j ^ 2) * ∑ i, x i ^ 2 := by
  -- Cauchy-Schwarz over the index pairs
  have hcs : (∑ i, ∑ j, M i j * (x i * x j)) ^ 2 ≤ (∑ i, ∑ j, M i j ^ 2) * (∑ i, ∑ j, (x i * x j) ^ 2) := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hx : ∑ i, ∑ j, (x i * x j) ^ 2 = (∑ i, x i ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  have e : ∑ i, ∑ j, M i j * x i * x j = ∑ i, ∑ j, M i j * (x i * x j) := by
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [hx] at hcs
  rw [e]
  have hS : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hX : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq hX, ← Real.sqrt_mul hS]
  exact Real.sqrt_le_sqrt hcs

end G2Num.Quad
