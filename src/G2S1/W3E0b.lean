/-
G2S1.W3E0b (W3a;: (E0) of Lemma A.4, the eigenvalues: |λ_1 - μ_1| ≤ cLam1·J⁸,
|λ_k - μ_k| ≤ cLam·J⁶ (k = 2, 3, 4) and λ_5 ≤ cTau·J⁴, at N = 3 and N = 4 (§A.5 l.2866; §A.8 table).
-/
import G2S1.W3E0a

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem cLam1_3 : cLam1 3 = 54 / 1000 := if_pos rfl
theorem cLam1_4 : cLam1 4 = 17 / 1000 := if_neg (by norm_num)
theorem cLam_3 : cLam 3 = 484 / 1000 := if_pos rfl
theorem cLam_4 : cLam 4 = 266 / 1000 := if_neg (by norm_num)
theorem cTau_3 : cTau 3 = 1 / 132 := if_pos rfl
theorem cTau_4 : cTau 4 = 1 / 376 := if_neg (by norm_num)

/-- the generic step: with τ, c and lower bounds μ_0 ≥ L0, μ_k ≥ L (k ≠ 0) above τ -/
theorem lam_err_core (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hM : (Mw N J).IsSymmetric) (τ c : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → ⟪Top N J q, q⟫_ℝ ≤ τ * ‖q‖ ^ 2)
    (hC : ∀ p ∈ H4 N, ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → |⟪Top N J p, q⟫_ℝ| ≤ c * ‖p‖ * ‖q‖)
    (k : Fin 4) (hμ : τ < hM.eigenvalues finrank_euclideanSpace_fin k) :
    |lam N J (k.val + 1) - hM.eigenvalues finrank_euclideanSpace_fin k| ≤
      c ^ 2 / (hM.eigenvalues finrank_euclideanSpace_fin k - τ) := by
  have lo := mu_le_lam hN hJ hM k.val k.isLt
  have hi := lam_upper hN hJ hM k τ c hτ0 hμ hτ hC
  rw [abs_of_nonneg (by simpa using sub_nonneg.mpr lo)]
  linarith

theorem errE0_lam (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw N J).IsSymmetric) :
    |lam N J 1 - hM.eigenvalues finrank_euclideanSpace_fin 0| ≤ cLam1 N * J ^ 8 ∧
    (∀ k : Fin 4, k ≠ 0 → |lam N J (k.val + 1) - hM.eigenvalues finrank_euclideanSpace_fin k| ≤ cLam N * J ^ 6) ∧
    lam N J 5 ≤ cTau N * J ^ 4 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ2p : 0 < J ^ 2 := by positivity
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  rcases hN with rfl | rfl
  · obtain ⟨hτ, hC⟩ := lemmaA1_inputs_N3 hJ hJ1
    obtain ⟨a1, -, -, -⟩ := lemA2_N3_a hJ hJ1 hM
    obtain ⟨-, -, b3, -⟩ := lemA2_N3_b hJ hJ1 hM
    obtain ⟨k1, -⟩ := kapE_bounds3 hJ hJ1
    rw [cLam1_3, cLam_3, cTau_3]
    have hτ0 : (0 : ℝ) ≤ J ^ 4 / 132 := by positivity
    have hc0 : (0 : ℝ) ≤ 2313 / 10000 * J ^ 4 := by positivity
    have hk : 0 < kapE 3 J := lt_of_lt_of_le (by positivity) k1
    refine ⟨?_, ?_, ?_⟩
    · have hμ : J ^ 4 / 132 < hM.eigenvalues finrank_euclideanSpace_fin 0 := by nlinarith
      have h := lam_err_core (by norm_num) hJ hM _ _ hτ0 hτ hC 0 hμ
      simp only [Fin.val_zero, zero_add] at h
      refine le_trans h ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_pos hJ 8, pow_pos hJ 4]
    · intro k hk0
      have hb := b3 k hk0
      rw [abs_le] at hb
      have hdiv := (le_div_iff₀ hk).mpr (show (1 - 48 / 100 * J) * kapE 3 J ≤ hM.eigenvalues finrank_euclideanSpace_fin k by
        have := hb.1; rw [le_sub_iff_add_le] at this
        have h2 := (le_div_iff₀ hk).mp (by linarith : 1 - 48 / 100 * J ≤ hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J)
        linarith)
      have hμk : (1 - 48 / 100 * J) * kapE 3 J ≤ hM.eigenvalues finrank_euclideanSpace_fin k := by
        have := hb.1
        have h2 := (le_div_iff₀ hk).mp (by linarith : 1 - 48 / 100 * J ≤ hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J)
        linarith
      have hL : 1105768 / 10000000 * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin k - J ^ 4 / 132 := by
        nlinarith [mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 1 - 48 / 100 * J by linarith)]
      have hμ : J ^ 4 / 132 < hM.eigenvalues finrank_euclideanSpace_fin k := by nlinarith
      refine le_trans (lam_err_core (by norm_num) hJ hM _ _ hτ0 hτ hC k hμ) ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 484 / 1000 * J ^ 6 by positivity), pow_pos hJ 6]
    · have h := lam5_le (by norm_num) hJ _ hτ0 hτ
      linarith
  · obtain ⟨hτ, hC⟩ := lemmaA1_inputs_N4 hJ hJ1
    obtain ⟨a1, -, -, -⟩ := lemA2_a hJ hJ1 hM
    obtain ⟨-, -, b3, -⟩ := lemA2_b hJ hJ1 hM
    obtain ⟨k1, -⟩ := kapE_bounds hJ hJ1
    rw [cLam1_4, cLam_4, cTau_4]
    have hτ0 : (0 : ℝ) ≤ J ^ 4 / 376 := by positivity
    have hk : 0 < kapE 4 J := lt_of_lt_of_le (by positivity) k1
    refine ⟨?_, ?_, ?_⟩
    · have hμ : J ^ 4 / 376 < hM.eigenvalues finrank_euclideanSpace_fin 0 := by nlinarith
      have h := lam_err_core (by norm_num) hJ hM _ _ hτ0 hτ hC 0 hμ
      simp only [Fin.val_zero, zero_add] at h
      refine le_trans h ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_pos hJ 8, pow_pos hJ 4]
    · intro k hk0
      have hb := b3 k hk0
      rw [abs_le] at hb
      have hμk : (1 - 36 / 100 * J) * kapE 4 J ≤ hM.eigenvalues finrank_euclideanSpace_fin k := by
        have := hb.1
        have h2 := (le_div_iff₀ hk).mp (by linarith : 1 - 36 / 100 * J ≤ hM.eigenvalues finrank_euclideanSpace_fin k / kapE 4 J)
        linarith
      have hL : 622747 / 10000000 * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin k - J ^ 4 / 376 := by
        nlinarith [mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 1 - 36 / 100 * J by linarith)]
      have hμ : J ^ 4 / 376 < hM.eigenvalues finrank_euclideanSpace_fin k := by nlinarith
      refine le_trans (lam_err_core (by norm_num) hJ hM _ _ hτ0 hτ hC k hμ) ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 266 / 1000 * J ^ 6 by positivity), pow_pos hJ 6]
    · have h := lam5_le (by norm_num) hJ _ hτ0 hτ
      linarith

end G2S1W
