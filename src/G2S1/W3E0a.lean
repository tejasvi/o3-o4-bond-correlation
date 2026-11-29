/-
G2S1.W3E0a (W3a;: (E0) of Lemma A.4, the eigenvalue part. λ_5 ≤ τ_∞, μ_k ≤ λ_k (min-max) and
λ_k ≤ μ_k + c²/(μ_k - τ_∞) (Lemma A.1 (ii) with W the span of the first k - 1 four-state eigenvectors), with the numbers of
Lemma A.2 (lemA2_a/b, lemA2_N3_a/b) and W2b's τ_∞, c.
-/
import G2S1.W3Flip

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- a symmetric map of ℝ⁴ is at most μ_k on the complement of its first k eigenvectors -/
theorem rayleigh_compl {M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)} (hM : M.IsSymmetric) (k : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4))
    (hx : ∀ j : Fin 4, j < k → ⟪hM.eigenvectorBasis finrank_euclideanSpace_fin j, x⟫_ℝ = 0) :
    ⟪M x, x⟫_ℝ ≤ hM.eigenvalues finrank_euclideanSpace_fin k * ‖x‖ ^ 2 := by
  set b := hM.eigenvectorBasis finrank_euclideanSpace_fin with hb
  set μ := hM.eigenvalues finrank_euclideanSpace_fin with hμ
  have hx' : x = ∑ i, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  have hMx : M x = ∑ i, (⟪b i, x⟫_ℝ * μ i) • b i := by
    conv_lhs => rw [hx']
    simp only [map_sum, map_smul, hb, hM.apply_eigenvectorBasis, smul_smul, RCLike.ofReal_real_eq_id, id]
    rfl
  have hinner : ⟪M x, x⟫_ℝ = ∑ i, μ i * ⟪b i, x⟫_ℝ ^ 2 := by
    rw [hMx, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]; ring
  have hnorm : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm x (b i)]; ring
  have hanti := hM.eigenvalues_antitone finrank_euclideanSpace_fin
  have a01 : μ 1 ≤ μ 0 := hanti (by decide)
  have a12 : μ 2 ≤ μ 1 := hanti (by decide)
  have a23 : μ 3 ≤ μ 2 := hanti (by decide)
  rw [hinner, hnorm]
  simp only [Fin.sum_univ_four]
  have s0 := sq_nonneg ⟪b 0, x⟫_ℝ; have s1 := sq_nonneg ⟪b 1, x⟫_ℝ
  have s2 := sq_nonneg ⟪b 2, x⟫_ℝ; have s3 := sq_nonneg ⟪b 3, x⟫_ℝ
  fin_cases k
  · simp only [Fin.zero_eta]
    nlinarith [mul_le_mul_of_nonneg_right a01 s1, mul_le_mul_of_nonneg_right (a12.trans a01) s2,
      mul_le_mul_of_nonneg_right ((a23.trans a12).trans a01) s3]
  · have h0 : ⟪b 0, x⟫_ℝ = 0 := hx 0 (by decide)
    simp only [Fin.mk_one, h0]
    nlinarith [mul_le_mul_of_nonneg_right a12 s2, mul_le_mul_of_nonneg_right (a23.trans a12) s3]
  · have h0 : ⟪b 0, x⟫_ℝ = 0 := hx 0 (by decide)
    have h1 : ⟪b 1, x⟫_ℝ = 0 := hx 1 (by decide)
    simp only [Fin.reduceFinMk, h0, h1]
    nlinarith [mul_le_mul_of_nonneg_right a23 s3]
  · have h0 : ⟪b 0, x⟫_ℝ = 0 := hx 0 (by decide)
    have h1 : ⟪b 1, x⟫_ℝ = 0 := hx 1 (by decide)
    have h2 : ⟪b 2, x⟫_ℝ = 0 := hx 2 (by decide)
    simp only [Fin.reduceFinMk, h0, h1, h2]
    nlinarith

theorem embw_coordw_of_mem (hN : 2 ≤ N) (p : Lp ℝ 2 (mu3 N)) (hp : p ∈ H4 N) : embw N (coordw N p) = p := by
  have : embw N (coordw N p) = Pw N p := by simp only [embw, coordw_apply, Pw_apply]
  rw [this, Pw_of_mem_H4 hN p hp]

/-- Lemma A.1 (ii) at the k-th four-state eigenvalue: λ_{k+1} ≤ μ_k + c²/(μ_k - τ) -/
theorem lam_upper (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hM : (Mw N J).IsSymmetric) (k : Fin 4) (τ c : ℝ) (hτ0 : 0 ≤ τ)
    (hμ : τ < hM.eigenvalues finrank_euclideanSpace_fin k)
    (hτ : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → ⟪Top N J q, q⟫_ℝ ≤ τ * ‖q‖ ^ 2)
    (hC : ∀ p ∈ H4 N, ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → |⟪Top N J p, q⟫_ℝ| ≤ c * ‖p‖ * ‖q‖) :
    lam N J (k.val + 1) ≤ hM.eigenvalues finrank_euclideanSpace_fin k +
      c ^ 2 / (hM.eigenvalues finrank_euclideanSpace_fin k - τ) := by
  set b := hM.eigenvectorBasis finrank_euclideanSpace_fin with hb
  set W : Submodule ℝ (Lp ℝ 2 (mu3 N)) :=
    Submodule.span ℝ (Set.range (fun i : Fin k.val => embw N (b (Fin.castLE (by omega) i)))) with hW
  have hWH : W ≤ H4 N := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact embw_mem_H4 _
  have hWk : Module.finrank ℝ W ≤ k.val + 1 - 1 := by
    have h := finrank_range_le_card (R := ℝ) (fun i : Fin k.val => embw N (b (Fin.castLE (by omega) i)))
    rw [Fintype.card_fin] at h
    simp only [Nat.add_sub_cancel]
    exact h
  refine lam_le_schur hN hJ (k.val + 1) (by omega) W hWH hWk τ _ c hτ0 hμ hτ hC ?_
  intro p hp hpW
  set x := coordw N p with hx
  have hpx : p = embw N x := (embw_coordw_of_mem hN p hp).symm
  have horth : ∀ j : Fin 4, j < k → ⟪b j, x⟫_ℝ = 0 := by
    intro j hj
    have hmem : embw N (b j) ∈ W := by
      rw [hW]
      have : b j = b (Fin.castLE (by omega) (⟨j.val, hj⟩ : Fin k.val)) := by congr 1
      rw [this]
      exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
    have h0 : ⟪embw N (b j), p⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hpW
    rw [real_inner_comm, hx, inner_coordw_left, real_inner_comm]
    exact h0
  have hR := rayleigh_compl hM k x horth
  have e1 : ⟪Top N J p, p⟫_ℝ = ⟪Mw N J x, x⟫_ℝ := by rw [inner_Mw hN, ← hpx]
  have e2 : ‖p‖ = ‖x‖ := by rw [hpx, norm_embw hN]
  rw [e1, e2]
  exact hR

end G2S1W
