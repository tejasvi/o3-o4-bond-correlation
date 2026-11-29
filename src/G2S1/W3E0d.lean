/-
G2S1.W3E0d (W3a;: (E0), the rotation inside the cluster at N = 3 and N = 4:
‖w_1‖ ≤ cW1·J⁸ and ‖w_k‖ ≤ cW·J³ (k = 2, 3, 4).
-/
import G2S1.W3E0c

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem errE0_w3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric) :
    ‖G2Num.Eigen.perpPart ((hM.eigenvectorBasis finrank_euclideanSpace_fin) 0) (coordw 3 (Pw 3 (phi 3 J 1)))‖ ≤
      cW1 3 * J ^ 8 ∧
    ∀ k : Fin 4, k ≠ 0 → ‖G2Num.Eigen.perpPart ((hM.eigenvectorBasis finrank_euclideanSpace_fin) k)
      (coordw 3 (Pw 3 (phi 3 J (k.val + 1))))‖ ≤ cW 3 * J ^ 3 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ2p : 0 < J ^ 2 := by positivity
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  have hJ8 : J ^ 8 ≤ 1 / 10000000000000000 := by nlinarith [pow_pos hJ 4]
  have hJJ : J ^ 2 * J ≤ J ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 (sq_nonneg J)
  have hJJ2 : J ^ 2 * J ^ 2 ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 (sq_nonneg J)
  have hJ88 : J ^ 8 * J ^ 8 ≤ J ^ 8 * (1 / 10000000000000000) := mul_le_mul_of_nonneg_left hJ8 (pow_pos hJ 8).le
  obtain ⟨l1, lk, -⟩ := errE0_lam (N := 3) (by norm_num) hJ hJ1 hM
  obtain ⟨hτ, hC⟩ := lemmaA1_inputs_N3 hJ hJ1
  obtain ⟨a1, -, -, -⟩ := lemA2_N3_a hJ hJ1 hM
  obtain ⟨g12, g23, b3, -⟩ := lemA2_N3_b hJ hJ1 hM
  obtain ⟨k1, k2⟩ := kapE_bounds3 hJ hJ1
  rw [cW1_3, cW_3]
  rw [cLam1_3] at l1
  simp only [cLam_3] at lk
  have hk : 0 < kapE 3 J := lt_of_lt_of_le (by positivity) k1
  have hτ0 : (0 : ℝ) ≤ J ^ 4 / 132 := by positivity
  have hc0 : (0 : ℝ) ≤ 2313 / 10000 * J ^ 4 := by positivity
  have hlo : ∀ k : Fin 4, k ≠ 0 → (1 - 48 / 100 * J) * kapE 3 J ≤ hM.eigenvalues finrank_euclideanSpace_fin k := by
    intro k hk0
    have hb := b3 k hk0; rw [abs_le] at hb
    have h2 := (le_div_iff₀ hk).mp (by linarith [hb.1] : 1 - 48 / 100 * J ≤ hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J)
    linarith
  have hhi : ∀ k : Fin 4, k ≠ 0 → hM.eigenvalues finrank_euclideanSpace_fin k ≤ 2 / 100000 := by
    intro k hk0
    have hb := b3 k hk0; rw [abs_le] at hb
    have h2 := (div_le_iff₀ hk).mp (by linarith [hb.2] : hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J ≤ 1 + 48 / 100 * J)
    nlinarith
  have g12' : 47 / 100 * kapE 3 J * J ≤ hM.eigenvalues finrank_euclideanSpace_fin 1 - hM.eigenvalues finrank_euclideanSpace_fin 2 := by
    have := (le_div_iff₀ hk).mp g12; linarith
  have g23' : 469 / 1000 * kapE 3 J * J ≤ hM.eigenvalues finrank_euclideanSpace_fin 2 - hM.eigenvalues finrank_euclideanSpace_fin 3 := by
    have := (le_div_iff₀ hk).mp g23; linarith
  obtain ⟨gp0, gpk⟩ := gaps_core hk hJ (by nlinarith) hhi g12' g23' (by norm_num) le_rfl (by norm_num) (by nlinarith)
  refine ⟨?_, ?_⟩
  · have hw := w_core (by norm_num) hJ hM _ _ hτ0 hc0 hτ hC 0 (9999 / 10000) (999999 / 1000000) (54 / 1000 * J ^ 8)
      (by norm_num) (by nlinarith) (fun i hi => gp0 i hi) l1 (by nlinarith [pow_pos hJ 8])
    refine le_trans hw ?_
    rw [div_div, div_le_iff₀ (by nlinarith [pow_pos hJ 8])]
    nlinarith [pow_pos hJ 8, pow_pos hJ 16]
  · intro k hk0
    have hL : 1105768 / 10000000 * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin k - J ^ 4 / 132 := by
      nlinarith [hlo k hk0, mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 1 - 48 / 100 * J by linarith), hJJ, hJJ2]
    have hδB : 521105 / 10000000 * J ^ 3 ≤ 469 / 1000 * kapE 3 J * J - 484 / 1000 * J ^ 6 := by
      nlinarith [mul_le_mul_of_nonneg_right k1 hJ.le, pow_pos hJ 3, mul_le_mul_of_nonneg_left hJ3 (pow_pos hJ 3).le]
    have hw := w_core (by norm_num) hJ hM _ _ hτ0 hc0 hτ hC k (469 / 1000 * kapE 3 J * J)
      (1105768 / 10000000 * J ^ 2) (484 / 1000 * J ^ 6) (by positivity) hL (gpk k hk0) (lk k hk0)
      (by nlinarith [pow_pos hJ 3])
    refine le_trans hw ?_
    have hprod : 1105768 / 10000000 * J ^ 2 * (521105 / 10000000 * J ^ 3) ≤
        1105768 / 10000000 * J ^ 2 * (469 / 1000 * kapE 3 J * J - 484 / 1000 * J ^ 6) :=
      mul_le_mul_of_nonneg_left hδB (by positivity)
    rw [div_div, div_le_iff₀ (mul_pos (by positivity) (by linarith [hδB, pow_pos hJ 3]))]
    have e1 := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 93 / 10 * J ^ 3 by positivity)
    have e2 : 93 / 10 * J ^ 3 * (1105768 / 10000000 * J ^ 2 * (521105 / 10000000 * J ^ 3)) =
        93 / 10 * (1105768 / 10000000) * (521105 / 10000000) * J ^ 8 := by ring
    have e3 : (2313 / 10000 * J ^ 4) ^ 2 = (2313 / 10000) ^ 2 * J ^ 8 := by ring
    have hJ8p : 0 ≤ J ^ 8 := by positivity
    rw [e3]
    linarith

theorem errE0_w4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric) :
    ‖G2Num.Eigen.perpPart ((hM.eigenvectorBasis finrank_euclideanSpace_fin) 0) (coordw 4 (Pw 4 (phi 4 J 1)))‖ ≤
      cW1 4 * J ^ 8 ∧
    ∀ k : Fin 4, k ≠ 0 → ‖G2Num.Eigen.perpPart ((hM.eigenvectorBasis finrank_euclideanSpace_fin) k)
      (coordw 4 (Pw 4 (phi 4 J (k.val + 1))))‖ ≤ cW 4 * J ^ 3 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ2p : 0 < J ^ 2 := by positivity
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  have hJ8 : J ^ 8 ≤ 1 / 10000000000000000 := by nlinarith [pow_pos hJ 4]
  have hJJ : J ^ 2 * J ≤ J ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 (sq_nonneg J)
  have hJJ2 : J ^ 2 * J ^ 2 ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 (sq_nonneg J)
  have hJ88 : J ^ 8 * J ^ 8 ≤ J ^ 8 * (1 / 10000000000000000) := mul_le_mul_of_nonneg_left hJ8 (pow_pos hJ 8).le
  obtain ⟨l1, lk, -⟩ := errE0_lam (N := 4) (by norm_num) hJ hJ1 hM
  obtain ⟨hτ, hC⟩ := lemmaA1_inputs_N4 hJ hJ1
  obtain ⟨a1, -, -, -⟩ := lemA2_a hJ hJ1 hM
  obtain ⟨g12, g23, b3, -⟩ := lemA2_b hJ hJ1 hM
  obtain ⟨k1, k2⟩ := kapE_bounds hJ hJ1
  rw [cW1_4, cW_4]
  rw [cLam1_4] at l1
  simp only [cLam_4] at lk
  have hk : 0 < kapE 4 J := lt_of_lt_of_le (by positivity) k1
  have hτ0 : (0 : ℝ) ≤ J ^ 4 / 376 := by positivity
  have hc0 : (0 : ℝ) ≤ 643 / 5000 * J ^ 4 := by positivity
  have hlo : ∀ k : Fin 4, k ≠ 0 → (1 - 36 / 100 * J) * kapE 4 J ≤ hM.eigenvalues finrank_euclideanSpace_fin k := by
    intro k hk0
    have hb := b3 k hk0; rw [abs_le] at hb
    have h2 := (le_div_iff₀ hk).mp (by linarith [hb.1] : 1 - 36 / 100 * J ≤ hM.eigenvalues finrank_euclideanSpace_fin k / kapE 4 J)
    linarith
  have hhi : ∀ k : Fin 4, k ≠ 0 → hM.eigenvalues finrank_euclideanSpace_fin k ≤ 2 / 100000 := by
    intro k hk0
    have hb := b3 k hk0; rw [abs_le] at hb
    have h2 := (div_le_iff₀ hk).mp (by linarith [hb.2] : hM.eigenvalues finrank_euclideanSpace_fin k / kapE 4 J ≤ 1 + 36 / 100 * J)
    nlinarith
  have g12' : 3522 / 10000 * kapE 4 J * J ≤ hM.eigenvalues finrank_euclideanSpace_fin 1 - hM.eigenvalues finrank_euclideanSpace_fin 2 := by
    have := (le_div_iff₀ hk).mp g12; linarith
  have g23' : 3516 / 10000 * kapE 4 J * J ≤ hM.eigenvalues finrank_euclideanSpace_fin 2 - hM.eigenvalues finrank_euclideanSpace_fin 3 := by
    have := (le_div_iff₀ hk).mp g23; linarith
  obtain ⟨gp0, gpk⟩ := gaps_core hk hJ (by nlinarith) hhi g12' g23' (by norm_num) le_rfl (by norm_num) (by nlinarith)
  refine ⟨?_, ?_⟩
  · have hw := w_core (by norm_num) hJ hM _ _ hτ0 hc0 hτ hC 0 (9999 / 10000) (999999 / 1000000) (17 / 1000 * J ^ 8)
      (by norm_num) (by nlinarith) (fun i hi => gp0 i hi) l1 (by nlinarith [pow_pos hJ 8])
    refine le_trans hw ?_
    rw [div_div, div_le_iff₀ (by nlinarith [pow_pos hJ 8])]
    nlinarith [pow_pos hJ 8, pow_pos hJ 16]
  · intro k hk0
    have hL : 622747 / 10000000 * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin k - J ^ 4 / 376 := by
      nlinarith [hlo k hk0, mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 1 - 36 / 100 * J by linarith), hJJ, hJJ2]
    have hδB : 219747 / 10000000 * J ^ 3 ≤ 3516 / 10000 * kapE 4 J * J - 266 / 1000 * J ^ 6 := by
      nlinarith [mul_le_mul_of_nonneg_right k1 hJ.le, pow_pos hJ 3, mul_le_mul_of_nonneg_left hJ3 (pow_pos hJ 3).le]
    have hw := w_core (by norm_num) hJ hM _ _ hτ0 hc0 hτ hC k (3516 / 10000 * kapE 4 J * J)
      (622747 / 10000000 * J ^ 2) (266 / 1000 * J ^ 6) (by positivity) hL (gpk k hk0) (lk k hk0)
      (by nlinarith [pow_pos hJ 3])
    refine le_trans hw ?_
    have hprod : 622747 / 10000000 * J ^ 2 * (219747 / 10000000 * J ^ 3) ≤
        622747 / 10000000 * J ^ 2 * (3516 / 10000 * kapE 4 J * J - 266 / 1000 * J ^ 6) :=
      mul_le_mul_of_nonneg_left hδB (by positivity)
    rw [div_div, div_le_iff₀ (mul_pos (by positivity) (by linarith [hδB, pow_pos hJ 3]))]
    have e1 := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 123 / 10 * J ^ 3 by positivity)
    have e2 : 123 / 10 * J ^ 3 * (622747 / 10000000 * J ^ 2 * (219747 / 10000000 * J ^ 3)) =
        123 / 10 * (622747 / 10000000) * (219747 / 10000000) * J ^ 8 := by ring
    have e3 : (643 / 5000 * J ^ 4) ^ 2 = (643 / 5000) ^ 2 * J ^ 8 := by ring
    have hJ8p : 0 ≤ J ^ 8 := by positivity
    rw [e3]
    linarith

theorem errE0_w (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw N J).IsSymmetric) :
    ‖G2Num.Eigen.perpPart ((hM.eigenvectorBasis finrank_euclideanSpace_fin) 0) (coordw N (Pw N (phi N J 1)))‖ ≤
      cW1 N * J ^ 8 ∧
    ∀ k : Fin 4, k ≠ 0 → ‖G2Num.Eigen.perpPart ((hM.eigenvectorBasis finrank_euclideanSpace_fin) k)
      (coordw N (Pw N (phi N J (k.val + 1))))‖ ≤ cW N * J ^ 3 := by
  rcases hN with rfl | rfl
  · exact errE0_w3 hJ hJ1 hM
  · exact errE0_w4 hJ hJ1 hM

end G2S1W
