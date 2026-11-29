/-
G2S1.W1Parity (W1 of the Theorem 6.5 assembly): the parity split of T_4 (tex l.2724-2736,.
In the basis e_0, e_+ = (e_110 + e_011)/√2, e_101, e_- = (e_110 - e_011)/√2: the entries of E_3 and μ_3 = κ_1 h_-, and e_- is
orthogonal under T to e_0, e_+ and e_101.
-/
import G2S1.W1Block2

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

def ePlus (N : ℕ) : Lp ℝ 2 (mu3 N) := (1 / Real.sqrt 2) • (eL N 1 + eL N 3)
def eMinus (N : ℕ) : Lp ℝ 2 (mu3 N) := (1 / Real.sqrt 2) • (eL N 1 - eL N 3)

/-- **the parity split** T_4 = E_3 ⊕ (μ_3) -/
theorem T4_parity (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) :
    ⟪eL N 0, Top N J (eL N 0)⟫_ℝ = momJ N 0 J ^ 5 ∧
    ⟪eL N 0, Top N J (ePlus N)⟫_ℝ = Real.sqrt (2 * N) * momJ N 0 J ^ 3 * momJ N 1 J ^ 2 ∧
    ⟪eL N 0, Top N J (eL N 2)⟫_ℝ = Real.sqrt N * momJ N 0 J ^ 2 * momJ N 1 J ^ 3 ∧
    ⟪ePlus N, Top N J (ePlus N)⟫_ℝ
      = momJ N 1 J ^ 2 * momJ N 0 J * (N * (momJ N 0 J * momJ N 2 J + momJ N 1 J ^ 2)) ∧
    ⟪ePlus N, Top N J (eL N 2)⟫_ℝ = momJ N 1 J ^ 2 * momJ N 0 J * (Real.sqrt 2 * N * momJ N 1 J * momJ N 2 J) ∧
    ⟪eL N 2, Top N J (eL N 2)⟫_ℝ
      = momJ N 1 J ^ 2 * momJ N 0 J * (N * (N * AJ N J ^ 2 + 2 * AJ N J * BJ N J + BJ N J ^ 2)) ∧
    ⟪eMinus N, Top N J (eMinus N)⟫_ℝ
      = momJ N 1 J ^ 2 * momJ N 0 J * (N * (momJ N 0 J * momJ N 2 J - momJ N 1 J ^ 2)) ∧
    ⟪eMinus N, Top N J (eL N 0)⟫_ℝ = 0 ∧ ⟪eMinus N, Top N J (ePlus N)⟫_ℝ = 0 ∧
    ⟪eMinus N, Top N J (eL N 2)⟫_ℝ = 0 := by
  have hT := T4_entry hN hJ
  have hk0 : 0 ≤ momJ N 0 J := by rw [momJ_zero_eq hN]; exact kConc_nonneg' hN 0 hJ.le
  have hk1 : 0 ≤ momJ N 1 J := by rw [momJ_one_eq hN]; exact kConc_nonneg' hN 1 hJ.le
  have h00 : Real.sqrt (momJ N 0 J ^ 3) * Real.sqrt (momJ N 0 J ^ 3) = momJ N 0 J ^ 3 :=
    Real.mul_self_sqrt (by positivity)
  have h11 : Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J) * Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J)
      = momJ N 1 J ^ 2 * momJ N 0 J := Real.mul_self_sqrt (by positivity)
  have h01 : Real.sqrt (momJ N 0 J ^ 3) * Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J) = momJ N 0 J ^ 2 * momJ N 1 J := by
    rw [← Real.sqrt_mul (by positivity), show momJ N 0 J ^ 3 * (momJ N 1 J ^ 2 * momJ N 0 J)
      = (momJ N 0 J ^ 2 * momJ N 1 J) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hr : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hr2 : (1 / Real.sqrt 2) * 2 = Real.sqrt 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith
  have hs2N : Real.sqrt (2 * N) = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) _
  simp only [ePlus, eMinus, map_smul, map_add, map_sub, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, hT]
  simp only [V4, kap, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination momJ N 0 J ^ 2 * h00
  · rw [hs2N]
    linear_combination (2 * (1 / Real.sqrt 2) * Real.sqrt N * momJ N 0 J * momJ N 1 J) * h01
      + (Real.sqrt N * momJ N 0 J ^ 3 * momJ N 1 J ^ 2) * hr2
  · linear_combination (Real.sqrt N * momJ N 1 J ^ 2) * h01
  · linear_combination (2 * N * (momJ N 0 J * momJ N 2 J + momJ N 1 J ^ 2) * (1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * h11
      + (2 * N * (momJ N 0 J * momJ N 2 J + momJ N 1 J ^ 2) * (momJ N 1 J ^ 2 * momJ N 0 J)) * hr
  · linear_combination (2 * (1 / Real.sqrt 2) * N * momJ N 1 J * momJ N 2 J) * h11
      + (momJ N 1 J ^ 2 * momJ N 0 J * N * momJ N 1 J * momJ N 2 J) * hr2
  · linear_combination (N * (N * AJ N J ^ 2 + 2 * AJ N J * BJ N J + BJ N J ^ 2)) * h11
  · linear_combination (2 * N * (momJ N 0 J * momJ N 2 J - momJ N 1 J ^ 2) * (1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * h11
      + (2 * N * (momJ N 0 J * momJ N 2 J - momJ N 1 J ^ 2) * (momJ N 1 J ^ 2 * momJ N 0 J)) * hr
  · ring
  · ring
  · ring

end G2S1W
