/-
G2S1.W3E0e (W3a;: tools for the tails χ_k of (E0): Mathlib's eigenvector basis of the four-state
block is ±(the W2c eigenvectors), the coordinate bounds of ψ̂_k = Pφ_k, and the split (λ - τ)‖χ‖ ≤ c_0|ψ̂(0)| + c_1‖P_1ψ̂‖
(Lemma A.1 (iii) with the two parts of C, §A.2's c_0 and c_1).
-/
import G2S1.W3E0d

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- a unit eigenvector for a simple eigenvalue is ± the given orthonormal eigenvector -/
theorem ebasis_eq_pm {M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)} (hM : M.IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, M (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) (k : Fin 4)
    (hinj : ∀ j : Fin 4, j ≠ k → hM.eigenvalues finrank_euclideanSpace_fin j ≠ hM.eigenvalues finrank_euclideanSpace_fin k) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ hM.eigenvectorBasis finrank_euclideanSpace_fin k = s • ψ k := by
  set e := hM.eigenvectorBasis finrank_euclideanSpace_fin k with he
  have hMe : M e = hM.eigenvalues finrank_euclideanSpace_fin k • e := by
    rw [he, hM.apply_eigenvectorBasis]; simp only [RCLike.ofReal_real_eq_id, id]
  have horth : ∀ j, j ≠ k → ⟪ψ j, e⟫_ℝ = 0 := by
    intro j hj
    have h1 : ⟪M (ψ j), e⟫_ℝ = ⟪ψ j, M e⟫_ℝ := hM (ψ j) e
    rw [heig j, hMe, real_inner_smul_left, real_inner_smul_right] at h1
    have h2 : (hM.eigenvalues finrank_euclideanSpace_fin j - hM.eigenvalues finrank_euclideanSpace_fin k) *
        ⟪ψ j, e⟫_ℝ = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h) (hinj j hj)
    · exact h
  have hek : e = ⟪ψ k, e⟫_ℝ • ψ k := by
    conv_lhs => rw [ortho_expand ψ hon e]
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [horth j hj, zero_smul]) (by simp)]
  have hn : ‖e‖ = 1 := (hM.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 k
  have hs : |⟪ψ k, e⟫_ℝ| = 1 := by
    have h := congrArg norm hek
    rw [norm_smul, hon.1 k, mul_one, hn, Real.norm_eq_abs] at h
    exact h.symm
  exact ⟨⟪ψ k, e⟫_ℝ, (abs_eq zero_le_one).mp hs, hek⟩

theorem abs_comp_le (w : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : |w i| ≤ ‖w‖ := by
  have h := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) w
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.norm_single] at h
  simpa using h

theorem perp_decomp (e x : EuclideanSpace ℝ (Fin 4)) : x = ⟪e, x⟫_ℝ • e + G2Num.Eigen.perpPart e x := by
  unfold G2Num.Eigen.perpPart; abel

/-- the e_0 coordinate of x = ⟨e, x⟩e + w -/
theorem comp0_le (e x : EuclideanSpace ℝ (Fin 4)) (he : ‖e‖ = 1) (hx : ‖x‖ ≤ 1) :
    |x 0| ≤ |e 0| + ‖G2Num.Eigen.perpPart e x‖ := by
  have hc : |⟪e, x⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm e x).trans (by rw [he, one_mul]; exact hx)
  have h0 : x 0 = ⟪e, x⟫_ℝ * e 0 + G2Num.Eigen.perpPart e x 0 := by
    conv_lhs => rw [perp_decomp e x]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h0]
  have hw := abs_comp_le (G2Num.Eigen.perpPart e x) 0
  calc |⟪e, x⟫_ℝ * e 0 + G2Num.Eigen.perpPart e x 0| ≤ |⟪e, x⟫_ℝ| * |e 0| + |G2Num.Eigen.perpPart e x 0| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * |e 0| + ‖G2Num.Eigen.perpPart e x‖ := by gcongr
    _ = |e 0| + ‖G2Num.Eigen.perpPart e x‖ := by ring

theorem norm_v4_sq (a b c d : ℝ) : ‖v4 a b c d‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_v4]; ring

/-- the level-1 part of x = ⟨e, x⟩e + w -/
theorem p1_le (e x : EuclideanSpace ℝ (Fin 4)) (he : ‖e‖ = 1) (hx : ‖x‖ ≤ 1) :
    ‖v4 0 (x 1) (x 2) (x 3)‖ ≤ ‖v4 0 (e 1) (e 2) (e 3)‖ + ‖G2Num.Eigen.perpPart e x‖ := by
  set w := G2Num.Eigen.perpPart e x with hwdef
  have hc : |⟪e, x⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm e x).trans (by rw [he, one_mul]; exact hx)
  have hxi : ∀ i, x i = ⟪e, x⟫_ℝ * e i + w i := fun i => by
    conv_lhs => rw [perp_decomp e x]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwdef]
  have hsplit : v4 0 (x 1) (x 2) (x 3) = ⟪e, x⟫_ℝ • v4 0 (e 1) (e 2) (e 3) + v4 0 (w 1) (w 2) (w 3) := by
    rw [v4_smul, v4_add, hxi 1, hxi 2, hxi 3]; congr 1; ring
  have hw3 : ‖v4 0 (w 1) (w 2) (w 3)‖ ≤ ‖w‖ := by
    have e1 := norm_v4_sq 0 (w 1) (w 2) (w 3)
    have e2 := norm_v4_sq (w 0) (w 1) (w 2) (w 3)
    rw [← v4_eta w] at e2
    nlinarith [norm_nonneg (v4 0 (w 1) (w 2) (w 3)), norm_nonneg w, sq_nonneg (w 0)]
  rw [hsplit]
  calc ‖⟪e, x⟫_ℝ • v4 0 (e 1) (e 2) (e 3) + v4 0 (w 1) (w 2) (w 3)‖
      ≤ ‖⟪e, x⟫_ℝ • v4 0 (e 1) (e 2) (e 3)‖ + ‖v4 0 (w 1) (w 2) (w 3)‖ := norm_add_le _ _
    _ ≤ 1 * ‖v4 0 (e 1) (e 2) (e 3)‖ + ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]; gcongr
    _ = ‖v4 0 (e 1) (e 2) (e 3)‖ + ‖w‖ := by ring

/-- Lemma A.1 (iii) with C split into C P_0 and C P_1 -/
theorem chi_split (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) (τ c0 c1 : ℝ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hτ : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → ⟪Top N J q, q⟫_ℝ ≤ τ * ‖q‖ ^ 2)
    (h0 : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → |⟪Top N J (eL N 0), q⟫_ℝ| ≤ c0 * ‖q‖)
    (h1 : ∀ p ∈ H4 N, ⟪eL N 0, p⟫_ℝ = 0 → ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) →
      |⟪Top N J p, q⟫_ℝ| ≤ c1 * ‖p‖ * ‖q‖)
    (hlam : τ < lam N J k) :
    (lam N J k - τ) * ‖Qw N (phi N J k)‖ ≤
      c0 * |⟪eL N 0, phi N J k⟫_ℝ| + c1 * ‖Pw N (phi N J k) - ⟪eL N 0, phi N J k⟫_ℝ • eL N 0‖ := by
  have hmem : phi N J k ∈ Hinv N := dPhi_mem hN hJ (k - 1)
  have hev : Top N J (phi N J k) = lam N J k • phi N J k := Top_dPhi hN hJ (k - 1)
  have hqH := Qw_mem hN (phi N J k)
  have hqe := Qw_orth hN (phi N J k)
  have h3 := hτ _ hqH hqe
  set φ := phi N J k with hφ
  set l := lam N J k with hl
  set x0 := ⟪eL N 0, φ⟫_ℝ with hx0
  set p1 := Pw N φ - x0 • eL N 0 with hp1
  have hp1H : p1 ∈ H4 N := Submodule.sub_mem _ (Pw_mem_H4 φ) (Submodule.smul_mem _ _ (eL_mem_H4 0))
  have he00 : ⟪eL N 0, eL N 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (eL_orthonormal' hN).1 0, one_pow]
  have hp10 : ⟪eL N 0, p1⟫_ℝ = 0 := by
    rw [hp1, inner_sub_right, inner_eL_Pw hN, real_inner_smul_right, he00, mul_one, hx0, sub_self]
  have hpq : Pw N φ + Qw N φ = φ := Pw_add_Qw φ hmem
  have hpq0 : ⟪Pw N φ, Qw N φ⟫_ℝ = 0 := inner_H4_orth hN _ _ (Pw_mem_H4 φ) (Qw_orth hN φ)
  have hA : ⟪Top N J φ, Qw N φ⟫_ℝ = l * ‖Qw N φ‖ ^ 2 := by
    have e := congrArg (fun z => ⟪z, Qw N φ⟫_ℝ) hpq
    rw [hev, real_inner_smul_left, ← e, inner_add_left, hpq0, zero_add, real_inner_self_eq_norm_sq]
  have hB : ⟪Top N J φ, Qw N φ⟫_ℝ = x0 * ⟪Top N J (eL N 0), Qw N φ⟫_ℝ + ⟪Top N J p1, Qw N φ⟫_ℝ +
      ⟪Top N J (Qw N φ), Qw N φ⟫_ℝ := by
    have e : φ = x0 • eL N 0 + p1 + Qw N φ := by
      calc φ = Pw N φ + Qw N φ := hpq.symm
        _ = x0 • eL N 0 + p1 + Qw N φ := by rw [hp1]; abel
    have eT : Top N J φ = Top N J (x0 • eL N 0 + p1 + Qw N φ) := congrArg (Top N J) e
    rw [eT, map_add, map_add, map_smul, inner_add_left, inner_add_left, real_inner_smul_left]
  have hb0 := h0 _ hqH hqe
  have hb1 := h1 p1 hp1H hp10 _ hqH hqe
  have hq0 : 0 ≤ ‖Qw N φ‖ := norm_nonneg _
  have key : (l - τ) * ‖Qw N φ‖ * ‖Qw N φ‖ ≤ (c0 * |x0| + c1 * ‖p1‖) * ‖Qw N φ‖ := by
    have t1 : x0 * ⟪Top N J (eL N 0), Qw N φ⟫_ℝ ≤ |x0| * (c0 * ‖Qw N φ‖) := by
      calc x0 * ⟪Top N J (eL N 0), Qw N φ⟫_ℝ ≤ |x0 * ⟪Top N J (eL N 0), Qw N φ⟫_ℝ| := le_abs_self _
        _ = |x0| * |⟪Top N J (eL N 0), Qw N φ⟫_ℝ| := abs_mul _ _
        _ ≤ |x0| * (c0 * ‖Qw N φ‖) := mul_le_mul_of_nonneg_left hb0 (abs_nonneg _)
    have t2 : ⟪Top N J p1, Qw N φ⟫_ℝ ≤ c1 * ‖p1‖ * ‖Qw N φ‖ := le_trans (le_abs_self _) hb1
    nlinarith
  rcases hq0.eq_or_lt with hz | hpos
  · rw [← hz, mul_zero]; positivity
  · exact le_of_mul_le_mul_right key hpos

end G2S1W
