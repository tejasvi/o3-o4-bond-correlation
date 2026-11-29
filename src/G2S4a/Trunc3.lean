/-
G2S4a.Trunc3 (Phase 2): the truncation-tail theorem (op mode of certint6: tau_inf = e^{2J} κ_Q, cQ = e^{2J} √(κ_Q κ_P)).
-/
import G2S4a.Trunc2

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

theorem PiS_orth (hN : 2 ≤ N) (s s' : Fin 3 → ℕ) (h : s ≠ s') (x y : Lp ℝ 2 (mu3 N)) :
    ⟪PiS N s x, PiS N s' y⟫_ℝ = 0 := by
  rw [sa_inner _ (PiS_isSelfAdjoint s), ← ContinuousLinearMap.comp_apply, PiS_comp hN, if_neg h]
  simp

theorem PiS_idem (hN : 2 ≤ N) (s : Fin 3 → ℕ) (x : Lp ℝ 2 (mu3 N)) : PiS N s (PiS N s x) = PiS N s x := by
  rw [← ContinuousLinearMap.comp_apply, PiS_comp hN, if_pos rfl]

theorem norm_sq_PiS (hN : 2 ≤ N) (s : Fin 3 → ℕ) (x : Lp ℝ 2 (mu3 N)) :
    ‖PiS N s x‖ ^ 2 = ⟪PiS N s x, x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sa_inner _ (PiS_isSelfAdjoint s), PiS_idem hN]
  exact real_inner_comm _ _

/-- the norm of a sum of pairwise orthogonal vectors -/
theorem norm_sq_sum_orth {ι : Type*} (F : Finset ι) (v : ι → Lp ℝ 2 (mu3 N))
    (hv : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ⟪v i, v j⟫_ℝ = 0) :
    ‖∑ i ∈ F, v i‖ ^ 2 = ∑ i ∈ F, ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq _
  · intro j hj hji; exact hv i hi j hj (Ne.symm hji)
  · intro h; exact absurd hi h

/-- Bessel for the projections Π_s -/
theorem sum_norm_sq_PiS_le (hN : 2 ≤ N) (F : Finset (Fin 3 → ℕ)) (x : Lp ℝ 2 (mu3 N)) :
    ∑ s ∈ F, ‖PiS N s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set S := ∑ s ∈ F, ‖PiS N s x‖ ^ 2
  have hS : S = ⟪∑ s ∈ F, PiS N s x, x⟫_ℝ := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun s _ => norm_sq_PiS hN s x
  have hnorm : ‖∑ s ∈ F, PiS N s x‖ ^ 2 = S :=
    norm_sq_sum_orth F _ fun i _ j _ hij => PiS_orth hN i j hij x x
  have h1 : S ≤ ‖∑ s ∈ F, PiS N s x‖ * ‖x‖ := hS ▸ real_inner_le_norm _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun s _ => sq_nonneg _
  have hy := norm_nonneg (∑ s ∈ F, PiS N s x)
  have hx := norm_nonneg x
  nlinarith [sq_nonneg (‖∑ s ∈ F, PiS N s x‖ - ‖x‖)]

/-- ‖Σ_{s ∈ F} c_s Π_s‖ ≤ M for |c_s| ≤ M -/
theorem norm_finite_diag_le (hN : 2 ≤ N) (F : Finset (Fin 3 → ℕ)) (c : (Fin 3 → ℕ) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ s ∈ F, |c s| ≤ M) : ‖∑ s ∈ F, c s • PiS N s‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hsq : ‖(∑ s ∈ F, c s • PiS N s) x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [ContinuousLinearMap.sum_apply]
    simp only [ContinuousLinearMap.smul_apply]
    rw [norm_sq_sum_orth F _ fun i _ j _ hij => by
      rw [inner_smul_left, inner_smul_right, PiS_orth hN i j hij]; simp]
    calc ∑ s ∈ F, ‖c s • PiS N s x‖ ^ 2 = ∑ s ∈ F, c s ^ 2 * ‖PiS N s x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ s ∈ F, M ^ 2 * ‖PiS N s x‖ ^ 2 := by
          refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc s hs) 2
      _ = M ^ 2 * ∑ s ∈ F, ‖PiS N s x‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ M ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left (sum_norm_sq_PiS_le hN F x) (sq_nonneg _)
      _ = (M * ‖x‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- ‖Σ'_s c_s Π_s‖ ≤ M for |c_s| ≤ M -/
theorem norm_diag_le (hN : 2 ≤ N) (c : (Fin 3 → ℕ) → ℝ) (A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N))
    (hA : HasSum (fun s => c s • PiS N s) A) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ s, |c s| ≤ M) : ‖A‖ ≤ M := by
  have hcl : IsClosed {B : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) | ‖B‖ ≤ M} := isClosed_le continuous_norm continuous_const
  exact hcl.mem_of_tendsto hA (Eventually.of_forall fun F => norm_finite_diag_le hN F c M hM fun s _ => hc s)

/-- the labels ≤ L in every row -/
def box (L : ℕ) : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => Finset.range (L + 1)

/-- P_L = Σ_{s ∈ box L} Π_s and Q_L = 1 - P_L -/
def PL (N L : ℕ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := ∑ s ∈ box L, PiS N s
def QL (N L : ℕ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := 1 - PL N L

theorem Khalf_comp_PiS (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) :
    Khalf N J ∘L PiS N s = Real.sqrt (kS N J s) • PiS N s := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.comp_apply, sa_inner _ (Khalf_isSelfAdjoint hN hJ), sa_inner _ (PiS_isSelfAdjoint s),
    ← ContinuousLinearMap.comp_apply (PiS N s), PiS_comp_Khalf hN hJ, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, inner_smul_right, inner_smul_left, conj_trivial,
    sa_inner _ (PiS_isSelfAdjoint s)]

theorem PL_comp_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    PL N L ∘L Khalf N J = ∑ s ∈ box L, Real.sqrt (kS N J s) • PiS N s := by
  ext1 x
  simp only [PL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← ContinuousLinearMap.comp_apply (PiS N s), PiS_comp_Khalf hN hJ s]

theorem Khalf_comp_PL (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    Khalf N J ∘L PL N L = ∑ s ∈ box L, Real.sqrt (kS N J s) • PiS N s := by
  ext1 x
  simp only [PL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← ContinuousLinearMap.comp_apply (Khalf N J), Khalf_comp_PiS hN hJ s]

/-- Q_L K^{1/2} = Σ_{s ∉ box L} √k_s Π_s -/
theorem hasSum_QL_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    HasSum (fun s => (if s ∈ box L then 0 else Real.sqrt (kS N J s)) • PiS N s) (QL N L ∘L Khalf N J) := by
  classical
  have h1 := hasSum_Khalf hN hJ (N := N)
  have h2 : HasSum (fun s => if s ∈ box L then Real.sqrt (kS N J s) • PiS N s else 0)
      (∑ s ∈ box L, (if s ∈ box L then Real.sqrt (kS N J s) • PiS N s else 0)) :=
    hasSum_sum_of_ne_finset_zero (fun s hs => by simp [hs])
  have h3 := h1.sub h2
  have hQ : QL N L ∘L Khalf N J = Khalf N J - ∑ s ∈ box L, (if s ∈ box L then Real.sqrt (kS N J s) • PiS N s else 0) := by
    rw [Finset.sum_ite_of_true (fun s hs => hs), ← PL_comp_Khalf hN hJ]
    ext1 x
    simp [QL]
  rw [hQ]
  refine h3.congr_fun fun s => ?_
  by_cases hs : s ∈ box L
  · simp only [hs, if_true, sub_self]
    exact zero_smul ℝ (PiS N s)
  · simp [hs]

theorem norm_QL_Khalf_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (κQ : ℝ) (hκQ : 0 ≤ κQ)
    (hk : ∀ s, s ∉ box L → kS N J s ≤ κQ) : ‖QL N L ∘L Khalf N J‖ ≤ Real.sqrt κQ := by
  refine norm_diag_le hN _ _ (hasSum_QL_Khalf hN hJ L) _ (Real.sqrt_nonneg _) fun s => ?_
  split_ifs with h
  · simp [Real.sqrt_nonneg]
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hk s h)

theorem norm_PL_Khalf_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (κP : ℝ) (hκP : 0 ≤ κP)
    (hk : ∀ s, s ∈ box L → kS N J s ≤ κP) : ‖PL N L ∘L Khalf N J‖ ≤ Real.sqrt κP := by
  rw [PL_comp_Khalf hN hJ]
  refine norm_finite_diag_le hN _ _ _ (Real.sqrt_nonneg _) fun s hs => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hk s hs)

theorem Khalf_comp_QL (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) : Khalf N J ∘L QL N L = QL N L ∘L Khalf N J := by
  have h := (Khalf_comp_PL hN hJ L).trans (PL_comp_Khalf hN hJ L).symm
  ext1 x
  have hx := congrArg (fun A => A x) h
  simp only [ContinuousLinearMap.comp_apply] at hx
  simp only [QL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    map_sub, hx]

theorem norm_mop_le (v : C(Col N, ℝ)) : ‖mop (mu3 N) v‖ ≤ ‖v‖ := by
  unfold mop
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- ‖V‖ ≤ e^{2J} -/
theorem norm_Vop_le {J : ℝ} (hJ : 0 ≤ J) : ‖Vop N J‖ ≤ Real.exp (2 * J) := by
  refine (norm_mop_le (vJ N J)).trans ?_
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun x => ?_
  simp only [vJ, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h1 := abs_dot_le (x 0) (x 1)
  have h2 := abs_dot_le (x 1) (x 2)
  unfold Xf Yf
  nlinarith [abs_le.mp h1, abs_le.mp h2]

/-- **the truncation-tail theorem**: ‖Q_L T Q_L‖ ≤ ‖V‖ κ_Q -/
theorem norm_QL_Top_QL_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (κQ : ℝ) (hκQ : 0 ≤ κQ)
    (hk : ∀ s, s ∉ box L → kS N J s ≤ κQ) : ‖QL N L ∘L Top N J ∘L QL N L‖ ≤ ‖Vop N J‖ * κQ := by
  have h : QL N L ∘L Top N J ∘L QL N L = (QL N L ∘L Khalf N J) ∘L Vop N J ∘L (QL N L ∘L Khalf N J) := by
    ext1 x
    have hx := congrArg (fun A => A x) (Khalf_comp_QL hN hJ L)
    simp only [ContinuousLinearMap.comp_apply] at hx
    simp only [Top, ContinuousLinearMap.comp_apply]
    rw [hx]
  rw [h]
  have hq := norm_QL_Khalf_le hN hJ L κQ hκQ hk
  calc ‖(QL N L ∘L Khalf N J) ∘L Vop N J ∘L (QL N L ∘L Khalf N J)‖
      ≤ ‖QL N L ∘L Khalf N J‖ * (‖Vop N J‖ * ‖QL N L ∘L Khalf N J‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt κQ * (‖Vop N J‖ * Real.sqrt κQ) := by gcongr
    _ = ‖Vop N J‖ * κQ := by
        rw [show Real.sqrt κQ * (‖Vop N J‖ * Real.sqrt κQ) = ‖Vop N J‖ * (Real.sqrt κQ * Real.sqrt κQ) by ring,
          Real.mul_self_sqrt hκQ]

/-- **the truncation-tail theorem**: ‖Q_L T P_L‖ ≤ ‖V‖ √(κ_Q κ_P) -/
theorem norm_QL_Top_PL_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (κQ κP : ℝ) (hκQ : 0 ≤ κQ) (hκP : 0 ≤ κP)
    (hkQ : ∀ s, s ∉ box L → kS N J s ≤ κQ) (hkP : ∀ s, s ∈ box L → kS N J s ≤ κP) :
    ‖QL N L ∘L Top N J ∘L PL N L‖ ≤ ‖Vop N J‖ * Real.sqrt (κQ * κP) := by
  have hKP : Khalf N J ∘L PL N L = PL N L ∘L Khalf N J := by rw [Khalf_comp_PL hN hJ, PL_comp_Khalf hN hJ]
  have h : QL N L ∘L Top N J ∘L PL N L = (QL N L ∘L Khalf N J) ∘L Vop N J ∘L (PL N L ∘L Khalf N J) := by
    ext1 x
    have hx := congrArg (fun A => A x) hKP
    simp only [ContinuousLinearMap.comp_apply] at hx
    simp only [Top, ContinuousLinearMap.comp_apply]
    rw [hx]
  rw [h]
  have hq := norm_QL_Khalf_le hN hJ L κQ hκQ hkQ
  have hp := norm_PL_Khalf_le hN hJ L κP hκP hkP
  calc ‖(QL N L ∘L Khalf N J) ∘L Vop N J ∘L (PL N L ∘L Khalf N J)‖
      ≤ ‖QL N L ∘L Khalf N J‖ * (‖Vop N J‖ * ‖PL N L ∘L Khalf N J‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt κQ * (‖Vop N J‖ * Real.sqrt κP) := by gcongr
    _ = ‖Vop N J‖ * Real.sqrt (κQ * κP) := by rw [Real.sqrt_mul hκQ]; ring

/-- the boundary vector above the cutoff: ‖Q_L b‖ ≤ √κ_Q ‖V‖ ‖1‖ (a cruder form of certint6's Qb) -/
theorem norm_QL_bvec_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (κQ : ℝ) (hκQ : 0 ≤ κQ)
    (hk : ∀ s, s ∉ box L → kS N J s ≤ κQ) : ‖QL N L (bvec N J)‖ ≤ Real.sqrt κQ * (‖Vop N J‖ * ‖one N‖) := by
  have h : QL N L (bvec N J) = (QL N L ∘L Khalf N J) (Vop N J (one N)) := rfl
  rw [h]
  calc ‖(QL N L ∘L Khalf N J) (Vop N J (one N))‖ ≤ ‖QL N L ∘L Khalf N J‖ * ‖Vop N J (one N)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.sqrt κQ * (‖Vop N J‖ * ‖one N‖) := by
        gcongr
        · exact norm_QL_Khalf_le hN hJ L κQ hκQ hk
        · exact ContinuousLinearMap.le_opNorm _ _

end G2S4a
