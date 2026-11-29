/-
G2S1.W2Glue (W2b of the Theorem 6.5 assembly;: the level bounds of Appendix A §A.2
(tex l.2789-2793). With V = 1 + JW + R_2, W = X + Y, |R_2| ≤ ρ_2, and W e_0 = (e_110 + e_011)/√N ∈ H_4 ("W changes the
level by at most one"): τ_∞ ≤ e^{2J} κ_2, c_0 ≤ ρ_2 (κ_0κ_2)^{1/2}, c_1 ≤ (2J + ρ_2)(κ_1κ_2)^{1/2}, c ≤ c_0 + c_1, first as
quadratic and bilinear forms on H ∩ H_4^⊥ (the inputs of Lemma A.1), then as the operator norms ‖T_∞‖, ‖CP_0‖, ‖CP_1‖, ‖C‖.
-/
import G2S1.W2Lev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- ρ_2 = e^{2J} - 1 - 2J (l.2780) -/
def rho2 (J : ℝ) : ℝ := Real.exp (2 * J) - 1 - 2 * J

/-- P_0, P_1: the projections onto levels 0 and 1 (l.2728) -/
def P0w (N : ℕ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := rank1 (eL N 0)
def P1w (N : ℕ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := rank1 (eL N 1) + rank1 (eL N 2) + rank1 (eL N 3)

/-! ### Scalars -/

theorem exp_sub_mono {u a : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) : Real.exp u - 1 - u ≤ Real.exp a - 1 - a := by
  have h1 : Real.exp a = Real.exp u * Real.exp (a - u) := by rw [← Real.exp_add]; ring_nf
  have h2 : (a - u) + 1 ≤ Real.exp (a - u) := Real.add_one_le_exp (a - u)
  have h3 : 1 ≤ Real.exp u := Real.one_le_exp hu
  nlinarith

/-- |e^u - 1 - u| ≤ e^a - 1 - a for |u| ≤ a -/
theorem abs_exp_sub_le {u a : ℝ} (hu : |u| ≤ a) : |Real.exp u - 1 - u| ≤ Real.exp a - 1 - a := by
  have h0 : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
  rw [abs_of_nonneg h0]
  rcases le_total 0 u with hu0 | hu0
  · exact exp_sub_mono hu0 (le_trans (le_abs_self u) hu)
  · have ht : 0 ≤ -u := by linarith
    have hta : -u ≤ a := by rw [abs_of_nonpos hu0] at hu; exact hu
    have hs : Real.exp u - 1 - u ≤ Real.exp (-u) - 1 - (-u) := by
      have h1 := Real.self_le_sinh_iff.mpr ht
      rw [Real.sinh_eq, neg_neg] at h1
      linarith
    exact hs.trans (exp_sub_mono ht hta)

theorem rho2_nonneg {J : ℝ} (hJ : 0 ≤ J) : 0 ≤ rho2 J := by
  have := abs_exp_sub_le (u := 2 * J) (a := 2 * J) (by rw [abs_of_nonneg (by linarith)])
  exact (abs_nonneg _).trans this

/-! ### V = 1 + JW + R_2 -/

/-- W = X + Y -/
def WC (N : ℕ) : C(Col N, ℝ) := XC N + YC N
/-- R_2 = V - 1 - JW -/
def R2C (N : ℕ) (J : ℝ) : C(Col N, ℝ) := vJ N J - 1 - J • WC N

theorem vJ_decomp (J : ℝ) : vJ N J = 1 + J • WC N + R2C N J := by
  unfold R2C; abel

theorem abs_WC_le (x : Col N) : |WC N x| ≤ 2 := by
  show |Xf x + Yf x| ≤ 2
  have h1 := abs_dot_le (x 0) (x 1)
  have h2 := abs_dot_le (x 1) (x 2)
  exact (abs_add_le _ _).trans (by unfold Xf Yf; linarith)

theorem norm_WC_le : ‖WC N‖ ≤ 2 :=
  (ContinuousMap.norm_le _ (by norm_num)).mpr fun x => by rw [Real.norm_eq_abs]; exact abs_WC_le x

theorem norm_R2C_le {J : ℝ} (hJ : 0 ≤ J) : ‖R2C N J‖ ≤ rho2 J :=
  (ContinuousMap.norm_le _ (rho2_nonneg hJ)).mpr fun x => by
    rw [Real.norm_eq_abs]
    show |Real.exp (J * (Xf x + Yf x)) - 1 - J * (Xf x + Yf x)| ≤ Real.exp (2 * J) - 1 - 2 * J
    refine abs_exp_sub_le ?_
    rw [abs_mul, abs_of_nonneg hJ]
    have := abs_WC_le (N := N) x
    exact (mul_le_mul_of_nonneg_left this hJ).trans (by linarith)

/-! ### Multiplication operators -/

theorem mop_add_v (v w : C(Col N, ℝ)) (f : Lp ℝ 2 (mu3 N)) :
    mop (mu3 N) (v + w) f = mop (mu3 N) v f + mop (mu3 N) w f := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [mop_ae (mu3 N) (v + w) f, mop_ae (mu3 N) v f, mop_ae (mu3 N) w f,
    Lp.coeFn_add (mop (mu3 N) v f) (mop (mu3 N) w f)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, ContinuousMap.add_apply]
  ring

theorem mop_smul_v (c : ℝ) (v : C(Col N, ℝ)) (f : Lp ℝ 2 (mu3 N)) :
    mop (mu3 N) (c • v) f = c • mop (mu3 N) v f := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [mop_ae (mu3 N) (c • v) f, mop_ae (mu3 N) v f, Lp.coeFn_smul c (mop (mu3 N) v f)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem mop_one_v (f : Lp ℝ 2 (mu3 N)) : mop (mu3 N) 1 f = f := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [mop_ae (mu3 N) 1 f] with x h1
  rw [h1, ContinuousMap.one_apply, one_mul]

theorem Vop_decomp (J : ℝ) (f : Lp ℝ 2 (mu3 N)) :
    Vop N J f = f + J • mop (mu3 N) (WC N) f + mop (mu3 N) (R2C N J) f := by
  show mop (mu3 N) (vJ N J) f = _
  rw [vJ_decomp, mop_add_v, mop_add_v, mop_one_v, mop_smul_v]

theorem norm_mop_apply_le (v : C(Col N, ℝ)) (f : Lp ℝ 2 (mu3 N)) : ‖mop (mu3 N) v f‖ ≤ ‖v‖ * ‖f‖ :=
  ((mop (mu3 N) v).le_opNorm f).trans (mul_le_mul_of_nonneg_right (norm_mop_le v) (norm_nonneg _))

/-! ### K^{1/2} on levels 0 and 1 -/

theorem kap_zero (hN : 2 ≤ N) (J : ℝ) : kap N J 0 = kap0 N J := by
  simp [kap, kap0, momJ_zero_eq hN]

theorem kap_level1 (hN : 2 ≤ N) (J : ℝ) (i : Fin 4) (hi : i ≠ 0) : kap N J i = kap1 N J := by
  fin_cases i
  · exact absurd rfl hi
  all_goals simp [kap, kap1, momJ_zero_eq hN, momJ_one_eq hN]

theorem Khalf_e0 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : Khalf N J (eL N 0) = Real.sqrt (kap0 N J) • eL N 0 := by
  rw [Khalf_eL hN hJ 0, kap_zero hN]

/-- K^{1/2} = √κ_1 on level 1 -/
theorem Khalf_level1 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (p : Lp ℝ 2 (mu3 N)) (hp : p ∈ H4 N)
    (hp0 : ⟪eL N 0, p⟫_ℝ = 0) : Khalf N J p = Real.sqrt (kap1 N J) • p := by
  have hP := Pw_of_mem_H4 hN p hp
  rw [Pw_apply, Fin.sum_univ_four, hp0, zero_smul, zero_add] at hP
  rw [← hP, map_add, map_add, map_smul, map_smul, map_smul, Khalf_eL hN hJ 1, Khalf_eL hN hJ 2, Khalf_eL hN hJ 3,
    kap_level1 hN J 1 (by decide), kap_level1 hN J 2 (by decide), kap_level1 hN J 3 (by decide)]
  simp only [smul_add, smul_smul, mul_comm]

/-! ### The forms -/

theorem T_inner_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (a b : Lp ℝ 2 (mu3 N)) :
    ⟪Top N J a, b⟫_ℝ = ⟪Vop N J (Khalf N J a), Khalf N J b⟫_ℝ := by
  simp only [G2S4a.Top, ContinuousLinearMap.comp_apply]
  exact sa_inner _ (Khalf_isSelfAdjoint hN hJ) _ _

theorem tau_inner_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (q : Lp ℝ 2 (mu3 N)) (hqH : q ∈ Hinv N)
    (hqe : ∀ i, ⟪eL N i, q⟫_ℝ = 0) : ⟪Top N J q, q⟫_ℝ ≤ Real.exp (2 * J) * kap2 N J * ‖q‖ ^ 2 := by
  have hK := Khalf_level2 hN hJ hJ1 q hqH hqe
  have hV := norm_Vop_le (N := N) hJ.le
  rw [T_inner_eq hN hJ]
  calc ⟪Vop N J (Khalf N J q), Khalf N J q⟫_ℝ ≤ ‖Vop N J (Khalf N J q)‖ * ‖Khalf N J q‖ := real_inner_le_norm _ _
    _ ≤ (‖Vop N J‖ * ‖Khalf N J q‖) * ‖Khalf N J q‖ :=
        mul_le_mul_of_nonneg_right ((Vop N J).le_opNorm _) (norm_nonneg _)
    _ = ‖Vop N J‖ * ‖Khalf N J q‖ ^ 2 := by ring
    _ ≤ Real.exp (2 * J) * (kap2 N J * ‖q‖ ^ 2) := mul_le_mul hV hK (sq_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * J) * kap2 N J * ‖q‖ ^ 2 := by ring

/-- |⟨T a, q⟩| ≤ e^{2J} κ_2 ‖a‖ ‖q‖ on H ∩ H_4^⊥ -/
theorem T_bilin_level2 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (a q : Lp ℝ 2 (mu3 N)) (haH : a ∈ Hinv N)
    (hae : ∀ i, ⟪eL N i, a⟫_ℝ = 0) (hqH : q ∈ Hinv N) (hqe : ∀ i, ⟪eL N i, q⟫_ℝ = 0) :
    |⟪Top N J a, q⟫_ℝ| ≤ Real.exp (2 * J) * kap2 N J * ‖a‖ * ‖q‖ := by
  have ha := norm_Khalf_level2 hN hJ hJ1 a haH hae
  have hq := norm_Khalf_level2 hN hJ hJ1 q hqH hqe
  have hV := norm_Vop_le (N := N) hJ.le
  have hk := kap2_nonneg hN hJ
  rw [T_inner_eq hN hJ]
  calc |⟪Vop N J (Khalf N J a), Khalf N J q⟫_ℝ| ≤ ‖Vop N J (Khalf N J a)‖ * ‖Khalf N J q‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖Vop N J‖ * ‖Khalf N J a‖) * ‖Khalf N J q‖ :=
        mul_le_mul_of_nonneg_right ((Vop N J).le_opNorm _) (norm_nonneg _)
    _ ≤ (Real.exp (2 * J) * (Real.sqrt (kap2 N J) * ‖a‖)) * (Real.sqrt (kap2 N J) * ‖q‖) := by
        gcongr
    _ = Real.exp (2 * J) * (Real.sqrt (kap2 N J) * Real.sqrt (kap2 N J)) * ‖a‖ * ‖q‖ := by ring
    _ = Real.exp (2 * J) * kap2 N J * ‖a‖ * ‖q‖ := by rw [Real.mul_self_sqrt hk]

theorem c0_inner_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (q : Lp ℝ 2 (mu3 N)) (hqH : q ∈ Hinv N)
    (hqe : ∀ i, ⟪eL N i, q⟫_ℝ = 0) : |⟪Top N J (eL N 0), q⟫_ℝ| ≤ rho2 J * Real.sqrt (kap0 N J * kap2 N J) * ‖q‖ := by
  have hK := norm_Khalf_level2 hN hJ hJ1 q hqH hqe
  have hk0 : 0 ≤ kap0 N J := pow_nonneg (kConc_pos hN 0 hJ).le 3
  have hsa := Khalf_isSelfAdjoint hN hJ
  -- ⟨e_0, K^{1/2} q⟩ = 0
  have h1 : ⟪eL N 0, Khalf N J q⟫_ℝ = 0 := by
    rw [← sa_inner _ hsa, Khalf_e0 hN hJ, real_inner_smul_left, hqe 0, mul_zero]
  -- ⟨W e_0, K^{1/2} q⟩ = 0: √N W e_0 = e_110 + e_011
  have hW : mop (mu3 N) (WC N) (eL N 0) = toL2 (mu3 N) (WC N) := by
    show mop (mu3 N) (WC N) (toL2 (mu3 N) 1) = _
    rw [← toL2_mul, mul_one]
  have hWe : Real.sqrt N • toL2 (mu3 N) (WC N) = eL N 1 + eL N 3 := by
    rw [← map_smul, WC, smul_add, map_add]
    rfl
  have h2 : ⟪mop (mu3 N) (WC N) (eL N 0), Khalf N J q⟫_ℝ = 0 := by
    rw [hW]
    have e : Real.sqrt N * ⟪toL2 (mu3 N) (WC N), Khalf N J q⟫_ℝ = 0 := by
      rw [← real_inner_smul_left, hWe, inner_add_left, ← sa_inner _ hsa, ← sa_inner _ hsa,
        Khalf_eL hN hJ 1, Khalf_eL hN hJ 3, real_inner_smul_left, real_inner_smul_left, hqe 1, hqe 3]
      ring
    have hs : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast (show 0 < N by omega))
    exact (mul_eq_zero.mp e).resolve_left hs
  have he0 : ‖eL N 0‖ = 1 := (eL_orthonormal' hN).1 0
  have h3 : |⟪mop (mu3 N) (R2C N J) (eL N 0), Khalf N J q⟫_ℝ| ≤ rho2 J * (Real.sqrt (kap2 N J) * ‖q‖) := by
    calc |⟪mop (mu3 N) (R2C N J) (eL N 0), Khalf N J q⟫_ℝ|
        ≤ ‖mop (mu3 N) (R2C N J) (eL N 0)‖ * ‖Khalf N J q‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖R2C N J‖ * ‖eL N 0‖) * (Real.sqrt (kap2 N J) * ‖q‖) :=
          mul_le_mul (norm_mop_apply_le _ _) hK (norm_nonneg _) (by positivity)
      _ ≤ (rho2 J * 1) * (Real.sqrt (kap2 N J) * ‖q‖) := by
          rw [he0]; gcongr; exact norm_R2C_le hJ.le
      _ = rho2 J * (Real.sqrt (kap2 N J) * ‖q‖) := by ring
  rw [T_inner_eq hN hJ, Khalf_e0 hN hJ, map_smul, real_inner_smul_left, Vop_decomp, inner_add_left, inner_add_left,
    h1, real_inner_smul_left, h2, mul_zero, zero_add, zero_add, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul hk0]
  calc Real.sqrt (kap0 N J) * |⟪mop (mu3 N) (R2C N J) (eL N 0), Khalf N J q⟫_ℝ|
      ≤ Real.sqrt (kap0 N J) * (rho2 J * (Real.sqrt (kap2 N J) * ‖q‖)) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = rho2 J * (Real.sqrt (kap0 N J) * Real.sqrt (kap2 N J)) * ‖q‖ := by ring

theorem c1_inner_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (p : Lp ℝ 2 (mu3 N)) (hp : p ∈ H4 N)
    (hp0 : ⟪eL N 0, p⟫_ℝ = 0) (q : Lp ℝ 2 (mu3 N)) (hqH : q ∈ Hinv N) (hqe : ∀ i, ⟪eL N i, q⟫_ℝ = 0) :
    |⟪Top N J p, q⟫_ℝ| ≤ (2 * J + rho2 J) * Real.sqrt (kap1 N J * kap2 N J) * ‖p‖ * ‖q‖ := by
  have hK := norm_Khalf_level2 hN hJ hJ1 q hqH hqe
  have hk1 : 0 ≤ kap1 N J := mul_nonneg (sq_nonneg _) (kConc_pos hN 0 hJ).le
  have hsa := Khalf_isSelfAdjoint hN hJ
  have h1 : ⟪p, Khalf N J q⟫_ℝ = 0 := by
    rw [← sa_inner _ hsa, Khalf_level1 hN hJ p hp hp0, real_inner_smul_left, inner_H4_orth hN p q hp hqe, mul_zero]
  have h2 : |⟪J • mop (mu3 N) (WC N) p, Khalf N J q⟫_ℝ| ≤ 2 * J * ‖p‖ * (Real.sqrt (kap2 N J) * ‖q‖) := by
    rw [real_inner_smul_left, abs_mul, abs_of_pos hJ]
    have := (abs_real_inner_le_norm (mop (mu3 N) (WC N) p) (Khalf N J q)).trans
      (mul_le_mul ((norm_mop_apply_le _ _).trans (mul_le_mul_of_nonneg_right norm_WC_le (norm_nonneg _))) hK
        (norm_nonneg _) (by positivity))
    nlinarith
  have h3 : |⟪mop (mu3 N) (R2C N J) p, Khalf N J q⟫_ℝ| ≤ rho2 J * ‖p‖ * (Real.sqrt (kap2 N J) * ‖q‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_mop_apply_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_R2C_le hJ.le) (norm_nonneg _))) hK (norm_nonneg _)
      (mul_nonneg (rho2_nonneg hJ.le) (norm_nonneg _)))
  rw [T_inner_eq hN hJ, Khalf_level1 hN hJ p hp hp0, map_smul, real_inner_smul_left, Vop_decomp, inner_add_left,
    inner_add_left, h1, zero_add, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hk1]
  have h4 := abs_add_le (⟪J • mop (mu3 N) (WC N) p, Khalf N J q⟫_ℝ) (⟪mop (mu3 N) (R2C N J) p, Khalf N J q⟫_ℝ)
  calc Real.sqrt (kap1 N J) * |⟪J • mop (mu3 N) (WC N) p, Khalf N J q⟫_ℝ + ⟪mop (mu3 N) (R2C N J) p, Khalf N J q⟫_ℝ|
      ≤ Real.sqrt (kap1 N J) * (2 * J * ‖p‖ * (Real.sqrt (kap2 N J) * ‖q‖) + rho2 J * ‖p‖ * (Real.sqrt (kap2 N J) * ‖q‖)) :=
        mul_le_mul_of_nonneg_left (h4.trans (add_le_add h2 h3)) (Real.sqrt_nonneg _)
    _ = (2 * J + rho2 J) * (Real.sqrt (kap1 N J) * Real.sqrt (kap2 N J)) * ‖p‖ * ‖q‖ := by ring

/-- the H_4 decomposition p = ⟨e_0, p⟩ e_0 + p_1 -/
theorem norm_perp_e0_le (hN : 2 ≤ N) (p : Lp ℝ 2 (mu3 N)) : ‖p - ⟪eL N 0, p⟫_ℝ • eL N 0‖ ≤ ‖p‖ := by
  have he : ⟪eL N 0, eL N 0⟫_ℝ = 1 := by rw [eL_orthonormal hN]; simp
  have h : ‖p - ⟪eL N 0, p⟫_ℝ • eL N 0‖ ^ 2 = ‖p‖ ^ 2 - ⟪eL N 0, p⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, he, real_inner_comm p]
    ring
  have h2 : ‖p - ⟪eL N 0, p⟫_ℝ • eL N 0‖ ^ 2 ≤ ‖p‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ⟪eL N 0, p⟫_ℝ]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem c_inner_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (p : Lp ℝ 2 (mu3 N)) (hp : p ∈ H4 N)
    (q : Lp ℝ 2 (mu3 N)) (hqH : q ∈ Hinv N) (hqe : ∀ i, ⟪eL N i, q⟫_ℝ = 0) :
    |⟪Top N J p, q⟫_ℝ| ≤ (rho2 J * Real.sqrt (kap0 N J * kap2 N J) + (2 * J + rho2 J) * Real.sqrt (kap1 N J * kap2 N J))
      * ‖p‖ * ‖q‖ := by
  set p1 := p - ⟪eL N 0, p⟫_ℝ • eL N 0 with hp1def
  have he : ⟪eL N 0, eL N 0⟫_ℝ = 1 := by rw [eL_orthonormal hN]; simp
  have hp1 : p1 ∈ H4 N := (H4 N).sub_mem hp ((H4 N).smul_mem _ (eL_mem_H4 0))
  have hp10 : ⟪eL N 0, p1⟫_ℝ = 0 := by rw [hp1def, inner_sub_right, real_inner_smul_right, he]; ring
  have hsplit : p = ⟪eL N 0, p⟫_ℝ • eL N 0 + p1 := by rw [hp1def]; abel
  have hc0 := c0_inner_le hN hJ hJ1 q hqH hqe
  have hc1 := c1_inner_le hN hJ hJ1 p1 hp1 hp10 q hqH hqe
  have hn1 := norm_perp_e0_le hN p
  have hn0 : |⟪eL N 0, p⟫_ℝ| ≤ ‖p‖ := by
    have := abs_real_inner_le_norm (eL N 0) p
    rwa [(eL_orthonormal' hN).1 0, one_mul] at this
  have hA : 0 ≤ rho2 J * Real.sqrt (kap0 N J * kap2 N J) := mul_nonneg (rho2_nonneg hJ.le) (Real.sqrt_nonneg _)
  have hB : 0 ≤ (2 * J + rho2 J) * Real.sqrt (kap1 N J * kap2 N J) :=
    mul_nonneg (by linarith [rho2_nonneg hJ.le]) (Real.sqrt_nonneg _)
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, inner_add_left, real_inner_smul_left]
  calc |⟪eL N 0, p⟫_ℝ * ⟪Top N J (eL N 0), q⟫_ℝ + ⟪Top N J p1, q⟫_ℝ|
      ≤ |⟪eL N 0, p⟫_ℝ| * |⟪Top N J (eL N 0), q⟫_ℝ| + |⟪Top N J p1, q⟫_ℝ| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖p‖ * (rho2 J * Real.sqrt (kap0 N J * kap2 N J) * ‖q‖)
        + (2 * J + rho2 J) * Real.sqrt (kap1 N J * kap2 N J) * ‖p1‖ * ‖q‖ :=
        add_le_add (mul_le_mul hn0 hc0 (abs_nonneg _) (norm_nonneg _)) hc1
    _ ≤ ‖p‖ * (rho2 J * Real.sqrt (kap0 N J * kap2 N J) * ‖q‖)
        + (2 * J + rho2 J) * Real.sqrt (kap1 N J * kap2 N J) * ‖p‖ * ‖q‖ := by
        gcongr
    _ = (rho2 J * Real.sqrt (kap0 N J * kap2 N J) + (2 * J + rho2 J) * Real.sqrt (kap1 N J * kap2 N J))
          * ‖p‖ * ‖q‖ := by ring

/-! ### Operator norms -/

theorem Qw_symm (x y : Lp ℝ 2 (mu3 N)) : ⟪Qw N x, y⟫_ℝ = ⟪x, Qw N y⟫_ℝ := by
  rw [Qw_apply, Qw_apply, inner_sub_left, inner_sub_right, sa_inner _ PH_isSelfAdjoint, Pw_symm]

theorem norm_Qw_le (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : ‖Qw N x‖ ≤ ‖x‖ := by
  have h : ‖Qw N x‖ ^ 2 = ⟪Qw N x, x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, Qw_symm, Qw_Qw hN]
    exact real_inner_comm _ _
  have h2 : ‖Qw N x‖ ^ 2 ≤ ‖Qw N x‖ * ‖x‖ := by rw [h]; exact real_inner_le_norm _ _
  rcases (norm_nonneg (Qw N x)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

theorem norm_Pw_le (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : ‖Pw N x‖ ≤ ‖x‖ := by
  have h : ‖Pw N x‖ ^ 2 = ⟪Pw N x, x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, Pw_symm, Pw_Pw hN]
    exact real_inner_comm _ _
  have h2 : ‖Pw N x‖ ^ 2 ≤ ‖Pw N x‖ * ‖x‖ := by rw [h]; exact real_inner_le_norm _ _
  rcases (norm_nonneg (Pw N x)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-- ‖Q T p‖ ≤ C when |⟨T p, q⟩| ≤ C ‖q‖ on H ∩ H_4^⊥ -/
theorem norm_Qw_T_le (hN : 2 ≤ N) (J : ℝ) (p : Lp ℝ 2 (mu3 N)) (C : ℝ) (hC0 : 0 ≤ C)
    (h : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → |⟪Top N J p, q⟫_ℝ| ≤ C * ‖q‖) : ‖Qw N (Top N J p)‖ ≤ C := by
  set w := Qw N (Top N J p)
  have h1 : ‖w‖ ^ 2 = ⟪Top N J p, Qw N w⟫_ℝ := by rw [← real_inner_self_eq_norm_sq, Qw_symm]
  have h2 : ‖w‖ ^ 2 ≤ C * ‖w‖ := by
    rw [h1]
    exact (le_abs_self _).trans ((h _ (Qw_mem hN w) (Qw_orth hN w)).trans
      (mul_le_mul_of_nonneg_left (norm_Qw_le hN w) hC0))
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hC0
  · nlinarith

theorem tau_norm_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) : ‖Tinf N J‖ ≤ Real.exp (2 * J) * kap2 N J := by
  have hk := kap2_nonneg hN hJ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h := norm_Qw_T_le hN J (Qw N x) (Real.exp (2 * J) * kap2 N J * ‖Qw N x‖) (by positivity) fun q hqH hqe =>
    T_bilin_level2 hN hJ hJ1 (Qw N x) q (Qw_mem hN x) (Qw_orth hN x) hqH hqe
  calc ‖Tinf N J x‖ = ‖Qw N (Top N J (Qw N x))‖ := rfl
    _ ≤ Real.exp (2 * J) * kap2 N J * ‖Qw N x‖ := h
    _ ≤ Real.exp (2 * J) * kap2 N J * ‖x‖ := mul_le_mul_of_nonneg_left (norm_Qw_le hN x) (by positivity)

theorem c0_norm_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) :
    ‖Cw N J ∘L P0w N‖ ≤ rho2 J * Real.sqrt (kap0 N J * kap2 N J) := by
  have hc : 0 ≤ rho2 J * Real.sqrt (kap0 N J * kap2 N J) := mul_nonneg (rho2_nonneg hJ.le) (Real.sqrt_nonneg _)
  have hQ := norm_Qw_T_le hN J (eL N 0) _ hc fun q hqH hqe => c0_inner_le hN hJ hJ1 q hqH hqe
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have e : (Cw N J ∘L P0w N) x = ⟪eL N 0, x⟫_ℝ • Qw N (Top N J (eL N 0)) := by
    simp only [Cw, P0w, ContinuousLinearMap.comp_apply, rank1_apply, map_smul, Pw_of_mem_H4 hN _ (eL_mem_H4 0)]
  rw [e, norm_smul, Real.norm_eq_abs]
  have hn0 : |⟪eL N 0, x⟫_ℝ| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm (eL N 0) x
    rwa [(eL_orthonormal' hN).1 0, one_mul] at this
  calc |⟪eL N 0, x⟫_ℝ| * ‖Qw N (Top N J (eL N 0))‖ ≤ ‖x‖ * (rho2 J * Real.sqrt (kap0 N J * kap2 N J)) :=
        mul_le_mul hn0 hQ (norm_nonneg _) (norm_nonneg _)
    _ = rho2 J * Real.sqrt (kap0 N J * kap2 N J) * ‖x‖ := by ring

theorem P1w_eq (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : P1w N x = Pw N (x - ⟪eL N 0, x⟫_ℝ • eL N 0) := by
  rw [map_sub, map_smul, Pw_of_mem_H4 hN _ (eL_mem_H4 0), Pw_apply, Fin.sum_univ_four]
  simp only [P1w, ContinuousLinearMap.add_apply, rank1_apply]
  abel

theorem c1_norm_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) :
    ‖Cw N J ∘L P1w N‖ ≤ (2 * J + rho2 J) * Real.sqrt (kap1 N J * kap2 N J) := by
  have hc : 0 ≤ (2 * J + rho2 J) * Real.sqrt (kap1 N J * kap2 N J) :=
    mul_nonneg (by linarith [rho2_nonneg hJ.le]) (Real.sqrt_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  set p := P1w N x with hpdef
  have hpH4 : p ∈ H4 N := by rw [hpdef, P1w_eq hN]; exact Pw_mem_H4 _
  have hp0 : ⟪eL N 0, p⟫_ℝ = 0 := by
    rw [hpdef, P1w_eq hN, inner_eL_Pw hN, inner_sub_right, real_inner_smul_right, eL_orthonormal hN]
    simp
  have hpn : ‖p‖ ≤ ‖x‖ := by
    rw [hpdef, P1w_eq hN]; exact (norm_Pw_le hN _).trans (norm_perp_e0_le hN x)
  have hQ := norm_Qw_T_le hN J p _ (mul_nonneg hc (norm_nonneg p)) fun q hqH hqe => by
    have := c1_inner_le hN hJ hJ1 p hpH4 hp0 q hqH hqe
    linarith
  have e : (Cw N J ∘L P1w N) x = Qw N (Top N J p) := by
    simp only [Cw, ContinuousLinearMap.comp_apply, ← hpdef, Pw_of_mem_H4 hN p hpH4]
  rw [e]
  exact hQ.trans (mul_le_mul_of_nonneg_left hpn hc)

theorem c_norm_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) :
    ‖Cw N J‖ ≤ rho2 J * Real.sqrt (kap0 N J * kap2 N J) + (2 * J + rho2 J) * Real.sqrt (kap1 N J * kap2 N J) := by
  have hc : 0 ≤ rho2 J * Real.sqrt (kap0 N J * kap2 N J) + (2 * J + rho2 J) * Real.sqrt (kap1 N J * kap2 N J) :=
    add_nonneg (mul_nonneg (rho2_nonneg hJ.le) (Real.sqrt_nonneg _))
      (mul_nonneg (by linarith [rho2_nonneg hJ.le]) (Real.sqrt_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have hQ := norm_Qw_T_le hN J (Pw N x) _ (mul_nonneg hc (norm_nonneg (Pw N x))) fun q hqH hqe => by
    have := c_inner_le hN hJ hJ1 (Pw N x) (Pw_mem_H4 x) q hqH hqe
    linarith
  calc ‖Cw N J x‖ = ‖Qw N (Top N J (Pw N x))‖ := rfl
    _ ≤ _ * ‖Pw N x‖ := hQ
    _ ≤ _ * ‖x‖ := mul_le_mul_of_nonneg_left (norm_Pw_le hN x) hc

end G2S1W
