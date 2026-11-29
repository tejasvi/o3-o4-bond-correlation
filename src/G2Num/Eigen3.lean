/-
G2Num.Eigen3 (library L6, part c; kernel-only): the steps behind the λ5 bound of the strip cover (lam5frob of the certified run,
ported as G2Num.PilotFullCoreN4.lam5Frob).
- `eigenvalue_nonpos_of_range`: a symmetric operator whose range has dimension ≤ k has λ_k ≤ 0 (eigenvalues in decreasing order,
  0-based index, so λ_k is the (k+1)-th largest).
- `eigenvalue_le_of_lowrank`: if F is symmetric with dim range F ≤ k and ⟨S x, x⟩ - ⟨F x, x⟩ ≤ ε ‖x‖² for all x, then λ_k(S) ≤ ε
  (Weyl's inequality against F). With F the rank-four frame model F(t) of lam5frob and ε a Frobenius bound (Eigen2.quad_frobenius)
  this is the Eckart-Young step of the λ5 bound.
- `quad_weighted_schur`: the weighted Schur test (Collatz-Wielandt form) used for the order-3 remainder of lam5frob: if M is
  symmetric, |M_ij| ≤ A_ij and Σ_j A_ij u_j ≤ ρ u_i with u > 0, then |Σ_ij M_ij x_i x_j| ≤ ρ Σ_i x_i². The entrywise bound A need
  not be symmetric.
-/
import G2Num.Eigen2

namespace G2Num.Eigen

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section lowrank

variable {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)

theorem eigenvalue_nonpos_of_range (k : ℕ) (hk : k < n) (hr : finrank ℝ (LinearMap.range T) ≤ k) :
    hT.eigenvalues hn ⟨k, hk⟩ ≤ 0 := by
  refine eigenvalue_le_of_orth hT hn k hk (LinearMap.range T) hr 0 (fun x hx => ?_)
  have h0 : inner ℝ (T x) x = 0 := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self T x) hx
  rw [h0, zero_mul]

end lowrank

section lowrank2

variable {S F : E →ₗ[ℝ] E} (hS : S.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)

theorem eigenvalue_le_of_lowrank (hF : F.IsSymmetric) (k : ℕ) (hk : k < n) (hr : finrank ℝ (LinearMap.range F) ≤ k) (ε : ℝ)
    (hE : ∀ x : E, inner ℝ (S x) x - inner ℝ (F x) x ≤ ε * ‖x‖ ^ 2) : hS.eigenvalues hn ⟨k, hk⟩ ≤ ε := by
  have h1 := weyl_upper hF hS hn k hk ε hE
  have h2 := eigenvalue_nonpos_of_range hF hn k hk hr
  linarith

end lowrank2

end G2Num.Eigen

namespace G2Num.Quad

theorem quad_weighted_schur {m : ℕ} (M A : Fin m → Fin m → ℝ) (u : Fin m → ℝ) (ρ : ℝ)
    (hM : ∀ i j, M i j = M j i) (hA : ∀ i j, |M i j| ≤ A i j) (hu : ∀ i, 0 < u i)
    (hrow : ∀ i, ∑ j, A i j * u j ≤ ρ * u i) (x : Fin m → ℝ) :
    |∑ i, ∑ j, M i j * x i * x j| ≤ ρ * ∑ i, x i ^ 2 := by
  have amgm : ∀ i j, |x i| * |x j| ≤ (u j / u i * x i ^ 2 + u i / u j * x j ^ 2) / 2 := by
    intro i j
    have hp := hu i
    have hq := hu j
    have hp' : u i ≠ 0 := hp.ne'
    have hq' : u j ≠ 0 := hq.ne'
    have e : (u j / u i * x i ^ 2 + u i / u j * x j ^ 2) / 2 =
        (u j ^ 2 * |x i| ^ 2 + u i ^ 2 * |x j| ^ 2) / (2 * (u i * u j)) := by
      rw [sq_abs, sq_abs]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u j * |x i| - u i * |x j|), abs_nonneg (x i), abs_nonneg (x j)]
  have h1 : |∑ i, ∑ j, M i j * x i * x j| ≤
      ∑ i, ∑ j, |M i j| * ((u j / u i * x i ^ 2 + u i / u j * x j ^ 2) / 2) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (amgm i j) (abs_nonneg _)
  have hsplit : ∑ i, ∑ j, |M i j| * ((u j / u i * x i ^ 2 + u i / u j * x j ^ 2) / 2) =
      (∑ i, x i ^ 2 / u i * ∑ j, |M i j| * u j + ∑ j, x j ^ 2 / u j * ∑ i, |M i j| * u i) / 2 := by
    have hA' : ∑ i, ∑ j, |M i j| * ((u j / u i * x i ^ 2 + u i / u j * x j ^ 2) / 2) =
        (∑ i, ∑ j, |M i j| * (u j / u i * x i ^ 2) + ∑ i, ∑ j, |M i j| * (u i / u j * x j ^ 2)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
    have hB1 : ∑ i, ∑ j, |M i j| * (u j / u i * x i ^ 2) = ∑ i, x i ^ 2 / u i * ∑ j, |M i j| * u j := by
      apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hB2 : ∑ i, ∑ j, |M i j| * (u i / u j * x j ^ 2) = ∑ j, x j ^ 2 / u j * ∑ i, |M i j| * u i := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hA', hB1, hB2]
  have hr1 : ∀ i, ∑ j, |M i j| * u j ≤ ρ * u i := fun i =>
    le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA i j) (le_of_lt (hu j))) (hrow i)
  have hr2 : ∀ j, ∑ i, |M i j| * u i ≤ ρ * u j := fun j => by
    have e : ∑ i, |M i j| * u i = ∑ i, |M j i| * u i := Finset.sum_congr rfl fun i _ => by rw [hM i j]
    rw [e]; exact hr1 j
  have hS1 : ∑ i, x i ^ 2 / u i * ∑ j, |M i j| * u j ≤ ρ * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
    have hxi : 0 ≤ x i ^ 2 / u i := div_nonneg (sq_nonneg _) (le_of_lt (hu i))
    have hne : u i ≠ 0 := (hu i).ne'
    calc x i ^ 2 / u i * ∑ j, |M i j| * u j ≤ x i ^ 2 / u i * (ρ * u i) := mul_le_mul_of_nonneg_left (hr1 i) hxi
      _ = ρ * x i ^ 2 := by field_simp
  have hS2 : ∑ j, x j ^ 2 / u j * ∑ i, |M i j| * u i ≤ ρ * ∑ j, x j ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
    have hxj : 0 ≤ x j ^ 2 / u j := div_nonneg (sq_nonneg _) (le_of_lt (hu j))
    have hne : u j ≠ 0 := (hu j).ne'
    calc x j ^ 2 / u j * ∑ i, |M i j| * u i ≤ x j ^ 2 / u j * (ρ * u j) := mul_le_mul_of_nonneg_left (hr2 j) hxj
      _ = ρ * x j ^ 2 := by field_simp
  rw [hsplit] at h1
  linarith

end G2Num.Quad
