/-
G2S1.W3E0c (W3a;: (E0) of Lemma A.4, the rotation inside the cluster: ‖w_1‖ ≤ cW1·J⁸ and
‖w_k‖ ≤ cW·J³ (k = 2, 3, 4), w_k the part of ψ̂_k = Pφ_k orthogonal to ψ_k (Lemma A.1 (iii), W2a's comp_bound).
-/
import G2S1.W3E0b

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem norm_phi_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) : ‖phi N J k‖ ≤ 1 := by
  unfold phi
  rcases dPhi_unit_or_zero _ (S0op_good hN hJ) (k - 1) with h | h <;> simp [h]

theorem norm_coordw_Pw_phi_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) : ‖coordw N (Pw N (phi N J k))‖ ≤ 1 := by
  rw [norm_coordw hN, Pw_Pw hN]
  exact (norm_Pw_le hN _).trans (norm_phi_le hN hJ k)

/-- the generic step: comp_bound with a lower bound L of μ_j - τ and an upper bound B of |λ - μ_j| below the gap δ -/
theorem w_core (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hM : (Mw N J).IsSymmetric) (τ c : ℝ) (hτ0 : 0 ≤ τ) (hc : 0 ≤ c)
    (hτ : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → ⟪Top N J q, q⟫_ℝ ≤ τ * ‖q‖ ^ 2)
    (hC : ∀ p ∈ H4 N, ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → |⟪Top N J p, q⟫_ℝ| ≤ c * ‖p‖ * ‖q‖)
    (j : Fin 4) (δ L B : ℝ) (hL : 0 < L) (hLμ : L ≤ hM.eigenvalues finrank_euclideanSpace_fin j - τ)
    (hδ : ∀ i : Fin 4, i ≠ j →
      δ ≤ |hM.eigenvalues finrank_euclideanSpace_fin i - hM.eigenvalues finrank_euclideanSpace_fin j|)
    (hgap : |lam N J (j.val + 1) - hM.eigenvalues finrank_euclideanSpace_fin j| ≤ B) (hB : B < δ) :
    ‖G2Num.Eigen.perpPart ((hM.eigenvectorBasis finrank_euclideanSpace_fin) j)
      (coordw N (Pw N (phi N J (j.val + 1))))‖ ≤ c ^ 2 / L / (δ - B) := by
  have lo := mu_le_lam hN hJ hM j.val j.isLt
  simp only [Fin.eta] at lo
  have hlam : τ < lam N J (j.val + 1) := by linarith
  have hcb := comp_bound hN hJ hM (j.val + 1) τ c hc hτ hC hlam j δ hδ (hgap.trans hB.le)
  have hn := norm_coordw_Pw_phi_le hN hJ (j.val + 1)
  have hl1 : L ≤ lam N J (j.val + 1) - τ := by linarith
  have hq : c ^ 2 / (lam N J (j.val + 1) - τ) ≤ c ^ 2 / L := div_le_div_of_nonneg_left (sq_nonneg c) hL hl1
  have hdB : 0 < δ - B := by linarith
  set P := ‖G2Num.Eigen.perpPart ((hM.eigenvectorBasis finrank_euclideanSpace_fin) j)
    (coordw N (Pw N (phi N J (j.val + 1))))‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  have h1 : (δ - B) * P ≤ (δ - |lam N J (j.val + 1) - hM.eigenvalues finrank_euclideanSpace_fin j|) * P :=
    mul_le_mul_of_nonneg_right (by linarith) hP0
  have h2 : c ^ 2 / (lam N J (j.val + 1) - τ) * ‖coordw N (Pw N (phi N J (j.val + 1)))‖ ≤ c ^ 2 / L := by
    calc _ ≤ c ^ 2 / L * ‖coordw N (Pw N (phi N J (j.val + 1)))‖ :=
          mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ ≤ c ^ 2 / L * 1 := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = c ^ 2 / L := mul_one _
  rw [le_div_iff₀ hdB, mul_comm]
  linarith

theorem cW1_3 : cW1 3 = 54 / 1000 := if_pos rfl
theorem cW1_4 : cW1 4 = 17 / 1000 := if_neg (by norm_num)
theorem cW_3 : cW 3 = 93 / 10 := if_pos rfl
theorem cW_4 : cW 4 = 123 / 10 := if_neg (by norm_num)

/-- the four-state spectrum seen from μ_j: the top eigenvalue is ≈ 1, the cluster ≈ κ_1 with gaps gm·κ_1·J -/
theorem gaps_core {μ : Fin 4 → ℝ} {κ J gm g12 g23 : ℝ} (hκ : 0 < κ) (hJ : 0 < J) (h0 : 99999 / 100000 ≤ μ 0)
    (hc : ∀ k : Fin 4, k ≠ 0 → μ k ≤ 2 / 100000) (h12 : g12 * κ * J ≤ μ 1 - μ 2) (h23 : g23 * κ * J ≤ μ 2 - μ 3)
    (hg1 : gm ≤ g12) (hg2 : gm ≤ g23) (hgm : 0 < gm) (hsmall : gm * κ * J ≤ 9999 / 10000) :
    (∀ i : Fin 4, i ≠ 0 → 9999 / 10000 ≤ |μ i - μ 0|) ∧
    ∀ j : Fin 4, j ≠ 0 → ∀ i : Fin 4, i ≠ j → gm * κ * J ≤ |μ i - μ j| := by
  have hkJ : 0 < κ * J := mul_pos hκ hJ
  have hp : 0 < gm * κ * J := by positivity
  have e12 : gm * κ * J ≤ g12 * κ * J := by nlinarith
  have e23 : gm * κ * J ≤ g23 * κ * J := by nlinarith
  have hc1 := hc 1 (by decide); have hc2 := hc 2 (by decide); have hc3 := hc 3 (by decide)
  constructor
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    all_goals (simp only [Fin.mk_one, Fin.reduceFinMk]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
  · intro j hj i hij
    fin_cases j <;> fin_cases i <;>
      first
        | exact absurd rfl hj
        | exact absurd rfl hij
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
           first
             | (rw [abs_of_nonneg (by linarith)]; linarith)
             | (rw [abs_of_nonpos (by linarith)]; linarith))

end G2S1W
