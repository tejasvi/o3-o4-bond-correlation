/-
G2Num.EigenMat (library L6, part d; kernel-only): the matrix bridge, and the λ5 bound of lam5frob in coordinates.
- `inner_toEuclideanLin`: ⟨M x, x⟩ = Σ_ij M_ij x_i x_j on EuclideanSpace ℝ (Fin m).
- `norm_sq_euclid`: ‖x‖² = Σ_i x_i².
- `lam_le_frobenius` (Eckart-Young step): for real matrices S, F whose linear maps are symmetric, with dim range F ≤ k, the eigenvalue
  λ_k (0-based, decreasing) of S is at most (Σ_ij (S_ij - F_ij)²)^{1/2}. The certified run applies it with S = S~(t) truncated to
  the admissible states and F = F(t) the rank-four frame model, after splitting S~(t) - F(t) = Σ_{n≤2} t^n (T_n - F_n) + ... .
-/
import G2Num.Eigen3

namespace G2Num.Eigen

open Module

theorem inner_toEuclideanLin {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (Matrix.toEuclideanLin M x) x = ∑ i, ∑ j, M i j * x i * x j := by
  simp only [Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem norm_sq_euclid {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp

theorem lam_le_frobenius {m k : ℕ} (hk : k < m) (S F : Matrix (Fin m) (Fin m) ℝ)
    (hS : (Matrix.toEuclideanLin S).IsSymmetric) (hF : (Matrix.toEuclideanLin F).IsSymmetric)
    (hr : finrank ℝ (LinearMap.range (Matrix.toEuclideanLin F)) ≤ k) :
    hS.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ≤ Real.sqrt (∑ i, ∑ j, (S i j - F i j) ^ 2) := by
  refine eigenvalue_le_of_lowrank hS finrank_euclideanSpace_fin hF k hk hr _ (fun x => ?_)
  rw [inner_toEuclideanLin, inner_toEuclideanLin, norm_sq_euclid]
  have hq := G2Num.Quad.quad_frobenius (fun i j => S i j - F i j) (fun i => x i)
  simp only at hq
  have e : ∑ i, ∑ j, S i j * x i * x j - ∑ i, ∑ j, F i j * x i * x j = ∑ i, ∑ j, (S i j - F i j) * x i * x j := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
  rw [e]
  exact le_trans (le_abs_self _) hq

end G2Num.Eigen
