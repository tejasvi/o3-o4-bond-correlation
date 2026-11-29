/-
G2S1.W3E0f (W3a;: (E0) of Lemma A.4, the tails: ‖χ_1‖ ≤ cChi1·J⁴ and ‖χ_k‖ ≤ cChi·J²
(k = 2, 3, 4), from chi_split with §A.2's c_0, c_1, the four-state forms of Lemma A.2(c) and the rotation bounds w_k.
-/
import G2S1.W3E0e

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem cChi1_3 : cChi1 3 = 174 / 1000 := if_pos rfl
theorem cChi1_4 : cChi1 4 = 103 / 1000 := if_neg (by norm_num)
theorem cChi_3 : cChi 3 = 53 / 100 := if_pos rfl
theorem cChi_4 : cChi 4 = 415 / 1000 := if_neg (by norm_num)

theorem c0_in4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (q : Lp ℝ 2 (mu3 4)) (hqH : q ∈ Hinv 4)
    (hqe : ∀ i, ⟪eL 4 i, q⟫_ℝ = 0) : |⟪Top 4 J (eL 4 0), q⟫_ℝ| ≤ 257 / 2500 * J ^ 4 * ‖q‖ := by
  have h := c0_inner_le (N := 4) (by norm_num) hJ (by linarith) q hqH hqe
  obtain ⟨e0, -, e2⟩ := kap_eq_N (N := 4) (by norm_num) hJ
  rw [e0, e2] at h; unfold rho2 at h
  exact h.trans (mul_le_mul_of_nonneg_right (G2Num.WeakA2PaperN4.c0_bound hJ.le hJ1) (norm_nonneg q))
theorem c1_in4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (p : Lp ℝ 2 (mu3 4)) (hp : p ∈ H4 4)
    (hp0 : ⟪eL 4 0, p⟫_ℝ = 0) (q : Lp ℝ 2 (mu3 4)) (hqH : q ∈ Hinv 4) (hqe : ∀ i, ⟪eL 4 i, q⟫_ℝ = 0) :
    |⟪Top 4 J p, q⟫_ℝ| ≤ 129 / 5000 * J ^ 4 * ‖p‖ * ‖q‖ := by
  have h := c1_inner_le (N := 4) (by norm_num) hJ (by linarith) p hp hp0 q hqH hqe
  obtain ⟨-, e1, e2⟩ := kap_eq_N (N := 4) (by norm_num) hJ
  rw [e1, e2] at h; unfold rho2 at h
  refine h.trans ?_
  have hb := G2Num.WeakA2PaperN4.c1_bound hJ.le hJ1
  have := mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg p) (norm_nonneg q))
  nlinarith [this]
theorem c0_in3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (q : Lp ℝ 2 (mu3 3)) (hqH : q ∈ Hinv 3)
    (hqe : ∀ i, ⟪eL 3 i, q⟫_ℝ = 0) : |⟪Top 3 J (eL 3 0), q⟫_ℝ| ≤ 34659 / 200000 * J ^ 4 * ‖q‖ := by
  have h := c0_inner_le (N := 3) (by norm_num) hJ (by linarith) q hqH hqe
  obtain ⟨e0, -, e2⟩ := kap_eq_N (N := 3) (by norm_num) hJ
  rw [e0, e2] at h; unfold rho2 at h
  exact h.trans (mul_le_mul_of_nonneg_right (G2Num.WeakA2PaperN3.c0_bound hJ.le hJ1) (norm_nonneg q))
theorem c1_in3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (p : Lp ℝ 2 (mu3 3)) (hp : p ∈ H4 3)
    (hp0 : ⟪eL 3 0, p⟫_ℝ = 0) (q : Lp ℝ 2 (mu3 3)) (hqH : q ∈ Hinv 3) (hqe : ∀ i, ⟪eL 3 i, q⟫_ℝ = 0) :
    |⟪Top 3 J p, q⟫_ℝ| ≤ 28983 / 500000 * J ^ 4 * ‖p‖ * ‖q‖ := by
  have h := c1_inner_le (N := 3) (by norm_num) hJ (by linarith) p hp hp0 q hqH hqe
  obtain ⟨-, e1, e2⟩ := kap_eq_N (N := 3) (by norm_num) hJ
  rw [e1, e2] at h; unfold rho2 at h
  refine h.trans ?_
  have hb := G2Num.WeakA2PaperN3.c1_bound hJ.le hJ1
  have := mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg p) (norm_nonneg q))
  nlinarith [this]

/-- the tail of φ_{j+1} from chi_split, in the four-state coordinates x of ψ̂ = Pφ -/
theorem chi_core (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hM : (Mw N J).IsSymmetric) (τ c0 c1 : ℝ) (hc0 : 0 ≤ c0)
    (hc1 : 0 ≤ c1)
    (hτ : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → ⟪Top N J q, q⟫_ℝ ≤ τ * ‖q‖ ^ 2)
    (h0 : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → |⟪Top N J (eL N 0), q⟫_ℝ| ≤ c0 * ‖q‖)
    (h1 : ∀ p ∈ H4 N, ⟪eL N 0, p⟫_ℝ = 0 → ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) →
      |⟪Top N J p, q⟫_ℝ| ≤ c1 * ‖p‖ * ‖q‖)
    (j : Fin 4) (L X P : ℝ) (hL : 0 < L) (hLμ : L ≤ hM.eigenvalues finrank_euclideanSpace_fin j - τ)
    (hX : |coordw N (Pw N (phi N J (j.val + 1))) 0| ≤ X)
    (hP : ‖v4 0 (coordw N (Pw N (phi N J (j.val + 1))) 1) (coordw N (Pw N (phi N J (j.val + 1))) 2)
      (coordw N (Pw N (phi N J (j.val + 1))) 3)‖ ≤ P) :
    ‖Qw N (phi N J (j.val + 1))‖ ≤ (c0 * X + c1 * P) / L := by
  have lo := mu_le_lam hN hJ hM j.val j.isLt
  simp only [Fin.eta] at lo
  have hlam : τ < lam N J (j.val + 1) := by linarith
  have hs := chi_split hN hJ (j.val + 1) τ c0 c1 hc0 hc1 hτ h0 h1 hlam
  set φ := phi N J (j.val + 1) with hφ
  set x := coordw N (Pw N φ) with hx
  have hx0 : ⟪eL N 0, φ⟫_ℝ = x 0 := by rw [hx, coordw_Pw hN, coordw_apply]
  have hPe : Pw N φ = embw N x := (embw_coordw_of_mem hN _ (Pw_mem_H4 φ)).symm
  have hp1 : Pw N φ - x 0 • eL N 0 = embw N (v4 0 (x 1) (x 2) (x 3)) := by
    have e1 : embw N x = x 0 • eL N 0 + x 1 • eL N 1 + x 2 • eL N 2 + x 3 • eL N 3 := by
      rw [embw, Fin.sum_univ_four]
    rw [hPe, e1, embw_v4]
    simp only [zero_smul, zero_add]
    abel
  rw [hx0, hp1, norm_embw hN] at hs
  have hL' : L ≤ lam N J (j.val + 1) - τ := by linarith
  have hq0 : 0 ≤ ‖Qw N φ‖ := norm_nonneg _
  rw [le_div_iff₀ hL]
  calc ‖Qw N φ‖ * L ≤ ‖Qw N φ‖ * (lam N J (j.val + 1) - τ) := mul_le_mul_of_nonneg_left hL' hq0
    _ = (lam N J (j.val + 1) - τ) * ‖Qw N φ‖ := mul_comm _ _
    _ ≤ c0 * |x 0| + c1 * ‖v4 0 (x 1) (x 2) (x 3)‖ := hs
    _ ≤ c0 * X + c1 * P := by gcongr

theorem v4_rest_le (x : EuclideanSpace ℝ (Fin 4)) : ‖v4 0 (x 1) (x 2) (x 3)‖ ≤ ‖x‖ := by
  have e1 := norm_v4_sq 0 (x 1) (x 2) (x 3)
  have e2 := norm_v4_sq (x 0) (x 1) (x 2) (x 3)
  rw [← v4_eta x] at e2
  nlinarith [norm_nonneg (v4 0 (x 1) (x 2) (x 3)), norm_nonneg x, sq_nonneg (x 0)]

end G2S1W
