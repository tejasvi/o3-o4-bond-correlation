/-
G2S4a.ModesA: T on H. T = K^{1/2} V K^{1/2} is compact, self-adjoint and ≥ 0, commutes with P_H; the eigen-data of
T on H by deflation of S_0 = T P_H (Section 6.3: "Let λ_1 > λ_2 ≥ ... ≥ 0 be the eigenvalues of T on H and φ_l unit
eigenvectors"); Jentzsch through T' = V^{1/2} K V^{1/2} = C* C, T = C C*, C = K^{1/2} V^{1/2}: ⟨φ_1, b⟩ ≠ 0.
-/
import G2S4a.Invariant

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

theorem vJ_pos (J : ℝ) (x : Col N) : 0 < vJ N J x := Real.exp_pos _

theorem Vop_nonneg (J : ℝ) (x : Lp ℝ 2 (mu3 N)) : 0 ≤ ⟪x, Vop N J x⟫_ℝ :=
  mop_nonneg _ _ (fun y => (vJ_pos J y).le) x

theorem Top_isSelfAdjoint (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : IsSelfAdjoint (Top N J) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, Top, ContinuousLinearMap.comp_apply]
  rw [sa_inner _ (Khalf_isSelfAdjoint hN hJ), sa_inner _ (Vop_isSelfAdjoint J),
    sa_inner _ (Khalf_isSelfAdjoint hN hJ)]

theorem Top_nonneg (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x : Lp ℝ 2 (mu3 N)) : 0 ≤ ⟪x, Top N J x⟫_ℝ := by
  simp only [Top, ContinuousLinearMap.comp_apply]
  rw [← sa_inner _ (Khalf_isSelfAdjoint hN hJ)]
  exact Vop_nonneg J _

theorem Khalf_isCompact (J : ℝ) : IsCompactOperator (Khalf N J) := isCompactOperator_kop _ _

theorem Top_isCompact (J : ℝ) : IsCompactOperator (Top N J) := by
  unfold Top
  exact ((Khalf_isCompact J).clm_comp (Vop N J)).clm_comp (Khalf N J)

/-- an operator preserving H that is self-adjoint commutes with P_H -/
theorem comm_PH (A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (hA : IsSelfAdjoint A)
    (hH : ∀ f ∈ Hinv N, A f ∈ Hinv N) (x : Lp ℝ 2 (mu3 N)) : PH N (A x) = A (PH N x) := by
  -- A(x - P x) ⊥ H, so P (A x) = P (A P x) = A P x
  have h1 : PH N (A (x - PH N x)) = 0 := by
    show (Hinv N).starProjection (A (x - PH N x)) = 0
    rw [Submodule.starProjection_apply_eq_zero_iff]
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← sa_inner _ hA]
    have hx : x - PH N x ∈ (Hinv N)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
    rw [Submodule.mem_orthogonal] at hx
    exact hx _ (hH u hu)
  have h2 : PH N (A (PH N x)) = A (PH N x) := PH_of_mem _ (hH _ (PH_mem x))
  rw [map_sub, map_sub, h2, sub_eq_zero] at h1
  exact h1

theorem PH_isSelfAdjoint : IsSelfAdjoint (PH N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right (Hinv N) x y

/-- S_0 = T P_H -/
def S0op (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := Top N J ∘L PH N

theorem S0op_good (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : GoodOp (S0op N J) := by
  have hc : ∀ x, PH N (Top N J x) = Top N J (PH N x) :=
    comm_PH _ (Top_isSelfAdjoint hN hJ) (fun f hf => Top_mem hN hJ f hf)
  refine ⟨(Top_isCompact J).comp_clm (PH N), ?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe, S0op, ContinuousLinearMap.comp_apply]
    rw [sa_inner _ (Top_isSelfAdjoint hN hJ), ← hc, sa_inner _ PH_isSelfAdjoint]
  · intro x
    simp only [S0op, ContinuousLinearMap.comp_apply]
    have : ⟪x, Top N J (PH N x)⟫_ℝ = ⟪PH N x, Top N J (PH N x)⟫_ℝ := by
      rw [← PH_of_mem (Top N J (PH N x)) (Top_mem hN hJ _ (PH_mem x)), ← sa_inner _ PH_isSelfAdjoint,
        PH_of_mem (Top N J (PH N x)) (Top_mem hN hJ _ (PH_mem x))]
    rw [this]
    exact Top_nonneg hN hJ _

/-! ### The eigen-data -/

/-- λ_k (k = 1, ..., 5), the eigenvalues of T on H in decreasing order (with multiplicity) -/
def lam (N : ℕ) (J : ℝ) (k : ℕ) : ℝ := dLam (S0op N J) (k - 1)
/-- φ_k (k = 1, ..., 4), orthonormal eigenvectors (φ_k = 0 only if H has dimension < k) -/
def phi (N : ℕ) (J : ℝ) (k : ℕ) : Lp ℝ 2 (mu3 N) := dPhi (S0op N J) (k - 1)
/-- Q_5, the spectral projection of T on H onto the modes l ≥ 5 -/
def Q5 (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) :=
  PH N - ∑ j ∈ Finset.range 4, rank1 (dPhi (S0op N J) j)

theorem deflOp_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) :
    ∀ k : ℕ, (∀ x, deflOp (S0op N J) k x ∈ Hinv N) ∧ dPhi (S0op N J) k ∈ Hinv N := by
  have hg := S0op_good hN hJ
  have hphi : ∀ k, (∀ x, deflOp (S0op N J) k x ∈ Hinv N) → dPhi (S0op N J) k ∈ Hinv N := by
    intro k hk
    by_cases hl : dLam (S0op N J) k = 0
    · rw [dPhi_zero_of _ hg k hl]; exact (Hinv N).zero_mem
    · have h := deflOp_dPhi _ hg k
      have : dPhi (S0op N J) k = (dLam (S0op N J) k)⁻¹ • deflOp (S0op N J) k (dPhi (S0op N J) k) := by
        rw [h, smul_smul, inv_mul_cancel₀ hl, one_smul]
      rw [this]
      exact (Hinv N).smul_mem _ (hk _)
  intro k
  induction k with
  | zero =>
    have h0 : ∀ x, deflOp (S0op N J) 0 x ∈ Hinv N := fun x => Top_mem hN hJ _ (PH_mem x)
    exact ⟨h0, hphi 0 h0⟩
  | succ k ih =>
    have h1 : ∀ x, deflOp (S0op N J) (k + 1) x ∈ Hinv N := by
      intro x
      rw [deflOp_succ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, rank1_apply]
      exact (Hinv N).sub_mem (ih.1 x) ((Hinv N).smul_mem _ ((Hinv N).smul_mem _ ih.2))
    exact ⟨h1, hphi (k + 1) h1⟩

theorem dPhi_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) : dPhi (S0op N J) k ∈ Hinv N :=
  (deflOp_mem hN hJ k).2

theorem deflOp_apply_of_orth (S : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (k : ℕ) (y : Lp ℝ 2 (mu3 N))
    (hy : ∀ j < k, ⟪dPhi S j, y⟫_ℝ = 0) : deflOp S k y = S y := by
  rw [deflOp_eq_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
  have : ∑ j ∈ Finset.range k, (dLam S j • rank1 (dPhi S j)) y = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ContinuousLinearMap.smul_apply, rank1_apply, hy j (Finset.mem_range.mp hj), zero_smul, smul_zero]
  rw [this, sub_zero]

/-- **T φ_k = λ_k φ_k** -/
theorem Top_dPhi (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) :
    Top N J (dPhi (S0op N J) k) = dLam (S0op N J) k • dPhi (S0op N J) k := by
  have hg := S0op_good hN hJ
  have h := deflOp_dPhi _ hg k
  rw [deflOp_apply_of_orth _ k _ (fun j hj => by
    rw [real_inner_comm]; exact (deflOp_kills _ hg k).2 j hj)] at h
  rw [← h]
  show Top N J (dPhi (S0op N J) k) = Top N J (PH N (dPhi (S0op N J) k))
  rw [PH_of_mem _ (dPhi_mem hN hJ k)]

theorem pow_apply_succ (A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (m : ℕ) (y : Lp ℝ 2 (mu3 N)) :
    (A ^ (m + 1)) y = A ((A ^ m) y) := by
  rw [pow_succ']; rfl

theorem norm_pow_apply_le (A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (m : ℕ) (y : Lp ℝ 2 (mu3 N)) :
    ‖(A ^ m) y‖ ≤ ‖A‖ ^ m * ‖y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_apply_succ]
    calc ‖A ((A ^ m) y)‖ ≤ ‖A‖ * ‖(A ^ m) y‖ := A.le_opNorm _
      _ ≤ ‖A‖ * (‖A‖ ^ m * ‖y‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖A‖ ^ (m + 1) * ‖y‖ := by ring

/-- on H ∩ {φ_j : j < k}ᗮ, T^m is bounded by λ_{k+1}^m -/
theorem norm_Top_pow_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) (y : Lp ℝ 2 (mu3 N)) (hyH : y ∈ Hinv N)
    (hy : ∀ j < k, ⟪dPhi (S0op N J) j, y⟫_ℝ = 0) (m : ℕ) :
    ‖(Top N J ^ m) y‖ ≤ dLam (S0op N J) k ^ m * ‖y‖ := by
  have hg := S0op_good hN hJ
  have hinv : ∀ m, (Top N J ^ m) y ∈ Hinv N ∧ (∀ j < k, ⟪dPhi (S0op N J) j, (Top N J ^ m) y⟫_ℝ = 0) ∧
      (Top N J ^ m) y = (deflOp (S0op N J) k ^ m) y := by
    intro m
    induction m with
    | zero => exact ⟨hyH, hy, rfl⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [pow_apply_succ]; exact Top_mem hN hJ _ h1
      · intro j hj
        rw [pow_apply_succ, ← sa_inner _ (Top_isSelfAdjoint hN hJ), Top_dPhi hN hJ j, inner_smul_left,
          h2 j hj, mul_zero]
      · rw [pow_apply_succ, pow_apply_succ, ← h3, deflOp_apply_of_orth _ k _ h2, S0op,
          ContinuousLinearMap.comp_apply, PH_of_mem _ h1]
  rw [(hinv m).2.2, dLam_eq_norm _ hg k]
  exact norm_pow_apply_le _ m y

end G2S4a
