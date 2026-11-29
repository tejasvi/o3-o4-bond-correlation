/-
G2S1.W2cA2cN3 (W2c part 3;: Lemma A.2 (c) at N = 3, the port of lemA2_c with the box
enclosure of ε_k (eps_box3, the printed N = 3 range) in place of the hand bound, and |ψ_k(0)| ≤ 0.2722 J² from psi0w bound.
-/
import G2S1.W2cA3EnvN3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

/-- Lemma A.2 (c): unit eigenvectors of the stated forms -/
theorem lemA2_N3_c {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric) :
    ∃ ψ : Fin 4 → EuclideanSpace ℝ (Fin 4), Orthonormal ℝ ψ ∧
      (∀ k, Mw 3 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) ∧
      (∃ β γ : ℝ, ψ 0 = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β ∧
        Real.sqrt 3 / 9 * J ^ 2 * (9998 / 10000) ≤ β ∧ β ≤ Real.sqrt 3 / 9 * J ^ 2 * (10002 / 10000) ∧
        Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000) ≤ γ ∧ γ ≤ Real.sqrt 3 / 27 * J ^ 3 * (10002 / 10000)) ∧
      ψ 2 = v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) ∧
      (∃ p2 p4 ε2 ε4 : ℝ,
        ψ 1 = v4 p2 (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) / Real.sqrt 2)
          (Real.sqrt (1 - p2 ^ 2) * Real.sin (Real.pi / 4 + ε2))
          (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) / Real.sqrt 2) ∧
        ψ 3 = v4 p4 (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2)
          (-(Real.sqrt (1 - p4 ^ 2) * Real.cos (Real.pi / 4 + ε4)))
          (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2) ∧
        106020 / 1000000 * J ≤ ε2 ∧ ε2 ≤ 106115 / 1000000 * J ∧ 106020 / 1000000 * J ≤ ε4 ∧ ε4 ≤ 106115 / 1000000 * J ∧
        |p2| ≤ 2722 / 10000 * J ^ 2 ∧ |p4| ≤ 2722 / 10000 * J ^ 2 ∧
        1 - J ^ 4 / 26 ≤ Real.sqrt (1 - p2 ^ 2) ∧ 1 - J ^ 4 / 26 ≤ Real.sqrt (1 - p4 ^ 2)) := by
  obtain ⟨t, zp, zm, ht, -, hzp, -, hzm, -, -, ψ, hon, heig, hψ⟩ := four_state_N3 hJ hJ1 hM
  have h := rg3 hJ hJ1
  have c1 := Real.cos_sq_add_sin_sq (thZ3 J zp)
  have c2 : Real.sin (thZ3 J zm) ^ 2 + (-Real.cos (thZ3 J zm)) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.sin_sq_add_cos_sq _
  obtain ⟨pp1, pp2⟩ := h.psi0_nu hzp c1
  obtain ⟨pm1, pm2⟩ := h.psi0_nu hzm c2
  have ebp := eps_box3 hJ hJ1 hzp
  have ebm := eps_box3 hJ hJ1 hzm
  push_cast at ebp ebm
  rw [le_div_iff₀ hJ, div_le_iff₀ hJ] at ebp ebm
  obtain ⟨ep1, ep2⟩ := ebp
  obtain ⟨em1, em2⟩ := ebm
  have hPH : (272188377807 : ℝ) / 1000000000000 * J ^ 2 ≤ 2722 / 10000 * J ^ 2 :=
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg J)
  obtain ⟨b1, b2⟩ := h.beta_bounds ht
  obtain ⟨g1, g2⟩ := h.gamma_bounds ht
  have s0 : Real.sqrt (∑ j, X43 J t zp zm 0 j ^ 2) =
      Real.sqrt (1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) := by
    congr 1
    simp only [X43, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have s1 : Real.sqrt (∑ j, X43 J t zp zm 1 j ^ 2) = Real.sqrt (1 + x0P3 J zp ^ 2) := by
    congr 1
    simp only [X43, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    linear_combination c1
  have s3 : Real.sqrt (∑ j, X43 J t zp zm 3 j ^ 2) = Real.sqrt (1 + x0M3 J zm ^ 2) := by
    congr 1
    simp only [X43, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    linear_combination c2
  have e2 : ∑ j, X43 J t zp zm 2 j • fr j = fr 3 := by
    simp only [X43, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, zero_smul, one_smul, zero_add]
  refine ⟨ψ, hon, heig, ⟨x1T3 J t / Real.sqrt 2, x2T3 J t, ?_, b1, b2, g1, g2⟩, ?_,
    ⟨x0P3 J zp / Real.sqrt (1 + x0P3 J zp ^ 2), x0M3 J zm / Real.sqrt (1 + x0M3 J zm ^ 2),
      epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zp) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zp)
        (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zp),
      epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zm) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zm)
        (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zm),
      ?_, ?_, by linarith [ep1], by linarith [ep2], by linarith [em1], by linarith [em2], le_trans pp1 hPH, le_trans pm1 hPH,
      pp2, pm2⟩⟩
  · rw [hψ 0, norm_frv, s0, frv_eq, rpow_neg_half (by positivity)]
    simp only [v4_smul, X43, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring
  · rw [hψ 2, e2, fr_orthonormal.1 3, div_one, one_smul]
    rfl
  · rw [hψ 1, norm_frv, s1, frv_eq, sqrt_one_sub_div]
    simp only [v4_smul, X43, thZ3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring
  · rw [hψ 3, norm_frv, s3, frv_eq, sqrt_one_sub_div]
    simp only [v4_smul, X43, thZ3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring

end G2S1W
