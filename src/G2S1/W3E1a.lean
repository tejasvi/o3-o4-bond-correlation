/-
G2S1.W3E1a (W3b;: tools for (E1) of Lemma A.4 (§A.5). K^{1/2} on H (norm √κ_0, and
√κ_1 off e_0), the splitting V = 1 + JW + R_2 on H, ρ_2 ≤ 2J² + (16/9)J³, ⟨e_0, V e_0⟩ ≥ 1, and the generic bound on the part
of b = K^{1/2}V1 orthogonal to φ_1: write K^{1/2}φ_1 = a e_0 + r, so that λ_1 φ_1 = a b + K^{1/2}V r.
-/
import G2S1.W3E0j

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem inner_eL_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : Fin 4) (x : Lp ℝ 2 (mu3 N)) :
    ⟪eL N i, Khalf N J x⟫_ℝ = Real.sqrt (kap N J i) * ⟪eL N i, x⟫_ℝ := by
  rw [← sa_inner _ (Khalf_isSelfAdjoint hN hJ), Khalf_eL hN hJ i, real_inner_smul_left]

theorem Khalf_Pw_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (y : Lp ℝ 2 (mu3 N)) : Khalf N J (Pw N y) ∈ H4 N := by
  rw [Pw_apply, map_sum]
  exact (H4 N).sum_mem fun i _ => by
    rw [map_smul, Khalf_eL hN hJ i, smul_smul]; exact (H4 N).smul_mem _ (eL_mem_H4 i)

theorem e1_kap0_nonneg (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : 0 ≤ kap0 N J := pow_nonneg (kConc_pos hN 0 hJ).le 3

theorem e1_kap1_nonneg (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : 0 ≤ kap1 N J :=
  mul_nonneg (sq_nonneg _) (kConc_pos hN 0 hJ).le

theorem e0_inner_self (hN : 2 ≤ N) : ⟪eL N 0, eL N 0⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, (eL_orthonormal' hN).1 0, one_pow]

theorem inner_e0_sq_le (hN : 2 ≤ N) (y : Lp ℝ 2 (mu3 N)) : ⟪eL N 0, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h := abs_real_inner_le_norm (eL N 0) y
  rw [(eL_orthonormal' hN).1 0, one_mul] at h
  exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

/-- ‖K^{1/2} y‖² ≤ κ_0 y_0² + κ_1 (‖y‖² - y_0²) on H, when κ_2 ≤ κ_1 -/
theorem Khalf_norm_sq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J)
    (y : Lp ℝ 2 (mu3 N)) (hy : y ∈ Hinv N) :
    ‖Khalf N J y‖ ^ 2 ≤ kap0 N J * ⟪eL N 0, y⟫_ℝ ^ 2 + kap1 N J * (‖y‖ ^ 2 - ⟪eL N 0, y⟫_ℝ ^ 2) := by
  have hk0 := e1_kap0_nonneg hN hJ
  have hk1 := e1_kap1_nonneg hN hJ
  have hQe := Qw_orth hN y
  have hKQe : ∀ i, ⟪eL N i, Khalf N J (Qw N y)⟫_ℝ = 0 := fun i => by
    rw [inner_eL_Khalf hN hJ, hQe i, mul_zero]
  have hKPmem := Khalf_Pw_mem hN hJ y
  have horth : ⟪Khalf N J (Pw N y), Khalf N J (Qw N y)⟫_ℝ = 0 := inner_H4_orth hN _ _ hKPmem hKQe
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [← map_add, Pw_add_Qw y hy] at hpy
  have hKPn : ‖Khalf N J (Pw N y)‖ ^ 2 = kap0 N J * ⟪eL N 0, y⟫_ℝ ^ 2 +
      kap1 N J * (⟪eL N 1, y⟫_ℝ ^ 2 + ⟪eL N 2, y⟫_ℝ ^ 2 + ⟪eL N 3, y⟫_ℝ ^ 2) := by
    rw [← Pw_of_mem_H4 hN _ hKPmem, norm_Pw_sq hN, Fin.sum_univ_four]
    simp only [inner_eL_Khalf hN hJ, inner_eL_Pw hN, mul_pow]
    rw [kap_zero hN, kap_level1 hN J 1 (by decide), kap_level1 hN J 2 (by decide), kap_level1 hN J 3 (by decide),
      Real.sq_sqrt hk0, Real.sq_sqrt hk1]
    ring
  have hKQn := Khalf_level2 hN hJ hJ1 (Qw N y) (Qw_mem hN y) hQe
  have hPyQ : ⟪Pw N y, Qw N y⟫_ℝ = 0 := inner_H4_orth hN _ _ (Pw_mem_H4 y) hQe
  have hyn := norm_add_sq_eq_norm_sq_add_norm_sq_real hPyQ
  rw [Pw_add_Qw y hy] at hyn
  have hPn := norm_Pw_sq hN y
  rw [Fin.sum_univ_four] at hPn
  have hy2 : ‖y‖ ^ 2 = ⟪eL N 0, y⟫_ℝ ^ 2 + ⟪eL N 1, y⟫_ℝ ^ 2 + ⟪eL N 2, y⟫_ℝ ^ 2 + ⟪eL N 3, y⟫_ℝ ^ 2 +
      ‖Qw N y‖ ^ 2 := by nlinarith [hyn, hPn]
  rw [hy2]
  nlinarith [hpy, hKPn, hKQn, mul_le_mul_of_nonneg_right hk21 (sq_nonneg ‖Qw N y‖)]

theorem Khalf_norm_le0 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J)
    (hk10 : kap1 N J ≤ kap0 N J) (y : Lp ℝ 2 (mu3 N)) (hy : y ∈ Hinv N) :
    ‖Khalf N J y‖ ≤ Real.sqrt (kap0 N J) * ‖y‖ := by
  have h := Khalf_norm_sq hN hJ hJ1 hk21 y hy
  have hy0 := inner_e0_sq_le hN y
  have h2 : ‖Khalf N J y‖ ^ 2 ≤ (Real.sqrt (kap0 N J) * ‖y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (e1_kap0_nonneg hN hJ)]
    nlinarith [mul_le_mul_of_nonneg_right hk10 (sub_nonneg.mpr hy0)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

theorem Khalf_norm_le1 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J)
    (y : Lp ℝ 2 (mu3 N)) (hy : y ∈ Hinv N) (hy0 : ⟪eL N 0, y⟫_ℝ = 0) :
    ‖Khalf N J y‖ ≤ Real.sqrt (kap1 N J) * ‖y‖ := by
  have h := Khalf_norm_sq hN hJ hJ1 hk21 y hy
  rw [hy0] at h
  have h2 : ‖Khalf N J y‖ ^ 2 ≤ (Real.sqrt (kap1 N J) * ‖y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (e1_kap1_nonneg hN hJ)]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-- ‖V y - y‖ ≤ (2J + ρ_2)‖y‖ -/
theorem Vop_sub_norm {J : ℝ} (hJ : 0 ≤ J) (y : Lp ℝ 2 (mu3 N)) : ‖Vop N J y - y‖ ≤ (2 * J + rho2 J) * ‖y‖ := by
  have h : Vop N J y - y = J • mop (mu3 N) (WC N) y + mop (mu3 N) (R2C N J) y := by
    rw [Vop_decomp]; abel
  rw [h]
  have h1 : ‖J • mop (mu3 N) (WC N) y‖ ≤ J * (2 * ‖y‖) := by
    rw [norm_smul, Real.norm_of_nonneg hJ]
    exact mul_le_mul_of_nonneg_left
      ((norm_mop_apply_le _ y).trans (mul_le_mul_of_nonneg_right norm_WC_le (norm_nonneg _))) hJ
  have h2 : ‖mop (mu3 N) (R2C N J) y‖ ≤ rho2 J * ‖y‖ :=
    (norm_mop_apply_le _ y).trans (mul_le_mul_of_nonneg_right (norm_R2C_le hJ) (norm_nonneg _))
  exact (norm_add_le _ _).trans (by nlinarith [h1, h2])

/-- ρ_2(J) = e^{2J} - 1 - 2J ≤ 2J² + (16/9)J³ for 0 ≤ J ≤ 1/100 -/
theorem rho2_le {J : ℝ} (hJ : 0 ≤ J) (hJ1 : J ≤ 1 / 100) : rho2 J ≤ 2 * J ^ 2 + 16 / 9 * J ^ 3 := by
  have h := Real.exp_bound' (x := 2 * J) (by linarith) (by linarith) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  unfold rho2
  nlinarith [h]

theorem eL0_eq_one : eL N 0 = one N := rfl

theorem inner_e0_W_e0 (hN : 2 ≤ N) : ⟪eL N 0, mop (mu3 N) (WC N) (eL N 0)⟫_ℝ = 0 := by
  have h1 : mop (mu3 N) (WC N) (eL N 0) = toL2 (mu3 N) (WC N) := by
    rw [eL0_eq_one, one, ← toL2_mul, mul_one]
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < N by omega))).ne'
  have hX : ⟪eL N 0, toL2 (mu3 N) (XC N)⟫_ℝ = 0 := by
    have h : ⟪eL N 0, eL N 1⟫_ℝ = 0 := (eL_orthonormal' hN).2 (show (0 : Fin 4) ≠ 1 by decide)
    have he1 : eL N 1 = Real.sqrt N • toL2 (mu3 N) (XC N) := by
      show toL2 (mu3 N) (eFn N 1) = _
      rw [show eFn N 1 = Real.sqrt N • XC N from rfl, map_smul]
    rw [he1, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hsN
  have hY : ⟪eL N 0, toL2 (mu3 N) (YC N)⟫_ℝ = 0 := by
    have h : ⟪eL N 0, eL N 3⟫_ℝ = 0 := (eL_orthonormal' hN).2 (show (0 : Fin 4) ≠ 3 by decide)
    have he3 : eL N 3 = Real.sqrt N • toL2 (mu3 N) (YC N) := by
      show toL2 (mu3 N) (eFn N 3) = _
      rw [show eFn N 3 = Real.sqrt N • YC N from rfl, map_smul]
    rw [he3, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hsN
  rw [h1, show WC N = XC N + YC N from rfl, map_add, inner_add_right, hX, hY, add_zero]

/-- ⟨e_0, V e_0⟩ = ∫ e^{JW} ≥ 1 -/
theorem inner_e0_Vop_e0 (hN : 2 ≤ N) {J : ℝ} : 1 ≤ ⟪eL N 0, Vop N J (eL N 0)⟫_ℝ := by
  rw [Vop_decomp, inner_add_right, inner_add_right, real_inner_smul_right, inner_e0_W_e0 hN, mul_zero, add_zero,
    e0_inner_self hN]
  have h2 : 0 ≤ ⟪eL N 0, mop (mu3 N) (R2C N J) (eL N 0)⟫_ℝ := mop_nonneg (mu3 N) (R2C N J) (fun x => by
    show 0 ≤ Real.exp (J * (Xf x + Yf x)) - 1 - J * (Xf x + Yf x)
    linarith [Real.add_one_le_exp (J * (Xf x + Yf x))]) _
  linarith

theorem proj_sq (φ y : Lp ℝ 2 (mu3 N)) (hφ : ‖φ‖ = 1) (t : ℝ) :
    ‖y - t • φ‖ ^ 2 = ‖y‖ ^ 2 - 2 * t * ⟪φ, y⟫_ℝ + t ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs, hφ, real_inner_comm φ y]
  ring

/-- the best approximation of y on the line of a unit φ -/
theorem proj_le (φ y : Lp ℝ 2 (mu3 N)) (hφ : ‖φ‖ = 1) (t : ℝ) : ‖y - ⟪φ, y⟫_ℝ • φ‖ ≤ ‖y - t • φ‖ := by
  have h3 : ‖y - ⟪φ, y⟫_ℝ • φ‖ ^ 2 ≤ ‖y - t • φ‖ ^ 2 := by
    rw [proj_sq φ y hφ, proj_sq φ y hφ]; nlinarith [sq_nonneg (t - ⟪φ, y⟫_ℝ)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3

/-- **the core of (E1)**: the part of b orthogonal to an eigenvector φ of T in H with |φ(0)| ≥ x0l -/
theorem e1_core (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1)
    (hk0 : 1 ≤ kap0 N J) (hk10 : kap1 N J ≤ kap0 N J) (hk21 : kap2 N J ≤ kap1 N J)
    (φ : Lp ℝ 2 (mu3 N)) (hφH : φ ∈ Hinv N) (hφ1 : ‖φ‖ = 1) (l1 : ℝ) (hT : Top N J φ = l1 • φ)
    (s1 s2 P X x0l R : ℝ) (hs1 : Real.sqrt (kap1 N J) ≤ s1) (hs2 : Real.sqrt (kap2 N J) ≤ s2)
    (hP : ‖Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0‖ ≤ P) (hX : ‖Qw N φ‖ ≤ X)
    (hx0l : 0 < x0l) (hx0 : x0l ≤ |⟪eL N 0, φ⟫_ℝ|) (hR : rho2 J ≤ R) :
    ‖bvec N J - ⟪φ, bvec N J⟫_ℝ • φ‖ ≤ (s1 * P + s2 * X) * (s1 + 2 * J + R) / x0l := by
  have hk0' : 0 ≤ kap0 N J := by linarith
  have hsk0 : 1 ≤ Real.sqrt (kap0 N J) := by
    have h := Real.sqrt_le_sqrt hk0; rwa [Real.sqrt_one] at h
  have he0H := eL_mem_Hinv hN 0
  have he0n := e0_inner_self hN
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt (kap0 N J) * ⟪eL N 0, φ⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Lp ℝ 2 (mu3 N), r = Khalf N J φ - a • eL N 0 := ⟨_, rfl⟩
  have habs : |a| = Real.sqrt (kap0 N J) * |⟪eL N 0, φ⟫_ℝ| := by
    rw [ha, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hapos : 0 < |a| := by rw [habs]; exact mul_pos (by linarith) (lt_of_lt_of_le hx0l hx0)
  have hrH : r ∈ Hinv N := by
    rw [hr]; exact (Hinv N).sub_mem (Khalf_mem hN hJ φ hφH) ((Hinv N).smul_mem _ he0H)
  have hr0 : ⟪eL N 0, r⟫_ℝ = 0 := by
    rw [hr, inner_sub_right, inner_eL_Khalf hN hJ, kap_zero hN, real_inner_smul_right, he0n, ha]; ring
  -- the eigen-equation λ_1 φ = a b + K^{1/2} V r
  have hK : Khalf N J φ = a • eL N 0 + r := by rw [hr]; abel
  have hTe : l1 • φ = a • bvec N J + Khalf N J (Vop N J r) := by
    rw [← hT]
    show Khalf N J (Vop N J (Khalf N J φ)) = _
    rw [hK, map_add, map_add, map_smul, map_smul, eL0_eq_one, bvec]
  have hb : bvec N J - (l1 / a) • φ = -(a⁻¹ • Khalf N J (Vop N J r)) := by
    have ha0 : a ≠ 0 := abs_pos.mp hapos
    have h : bvec N J = a⁻¹ • (l1 • φ) - a⁻¹ • Khalf N J (Vop N J r) := by
      rw [hTe, smul_add, smul_smul, inv_mul_cancel₀ ha0, one_smul]; abel
    rw [h, smul_smul, div_eq_inv_mul]; abel
  have h1 := proj_le φ (bvec N J) hφ1 (l1 / a)
  rw [hb, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_eq_div] at h1
  have hbK := (le_div_iff₀ hapos).mp h1
  -- ‖K^{1/2} V r‖ ≤ √κ_1 ‖r‖ + √κ_0 (2J + ρ_2) ‖r‖
  have hVr : Khalf N J (Vop N J r) = Khalf N J r + Khalf N J (Vop N J r - r) := by
    rw [← map_add]; congr 1; abel
  have hK1 := Khalf_norm_le1 hN hJ hJ1 hk21 r hrH hr0
  have hdH : Vop N J r - r ∈ Hinv N := (Hinv N).sub_mem (Vop_mem J r hrH) hrH
  have hK2 : ‖Khalf N J (Vop N J r - r)‖ ≤ Real.sqrt (kap0 N J) * ((2 * J + rho2 J) * ‖r‖) :=
    (Khalf_norm_le0 hN hJ hJ1 hk21 hk10 _ hdH).trans
      (mul_le_mul_of_nonneg_left (Vop_sub_norm hJ.le r) (Real.sqrt_nonneg _))
  have hKn : ‖Khalf N J (Vop N J r)‖ ≤ Real.sqrt (kap1 N J) * ‖r‖ +
      Real.sqrt (kap0 N J) * ((2 * J + rho2 J) * ‖r‖) := by
    rw [hVr]; exact (norm_add_le _ _).trans (add_le_add hK1 hK2)
  -- r = √κ_1 (P_w φ - φ(0) e_0) + K^{1/2} Q_w φ
  have hKe0 : Khalf N J (⟪eL N 0, φ⟫_ℝ • eL N 0) = a • eL N 0 := by
    rw [map_smul, Khalf_e0 hN hJ, smul_smul, ha, mul_comm]
  have hsplitφ : φ - ⟪eL N 0, φ⟫_ℝ • eL N 0 = (Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0) + Qw N φ := by
    have h := Pw_add_Qw φ hφH
    calc φ - ⟪eL N 0, φ⟫_ℝ • eL N 0 = (Pw N φ + Qw N φ) - ⟪eL N 0, φ⟫_ℝ • eL N 0 := by rw [h]
      _ = _ := by abel
  have hlev1 := Khalf_level1 hN hJ (Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0)
    ((H4 N).sub_mem (Pw_mem_H4 φ) ((H4 N).smul_mem _ (eL_mem_H4 0)))
    (by rw [inner_sub_right, inner_eL_Pw hN, real_inner_smul_right, he0n]; ring)
  have hr' : r = Real.sqrt (kap1 N J) • (Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0) + Khalf N J (Qw N φ) := by
    rw [hr, ← hKe0, ← map_sub, hsplitφ, map_add, hlev1]
  have hrn : ‖r‖ ≤ s1 * P + s2 * X := by
    rw [hr']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul hs1 hP (norm_nonneg _) (le_trans (Real.sqrt_nonneg _) hs1)
    · exact (norm_Khalf_level2 hN hJ hJ1 _ (Qw_mem hN φ) (Qw_orth hN φ)).trans
        (mul_le_mul hs2 hX (norm_nonneg _) (le_trans (Real.sqrt_nonneg _) hs2))
  -- assemble
  have hρ0 := rho2_nonneg hJ.le
  have hr0n := norm_nonneg r
  have hbn := norm_nonneg (bvec N J - ⟪φ, bvec N J⟫_ℝ • φ)
  have hk1n := Real.sqrt_nonneg (kap1 N J)
  have hG1 : ‖bvec N J - ⟪φ, bvec N J⟫_ℝ • φ‖ * x0l * Real.sqrt (kap0 N J) ≤
      (Real.sqrt (kap1 N J) + (2 * J + rho2 J)) * ‖r‖ * Real.sqrt (kap0 N J) := by
    rw [habs] at hbK
    have ha1 : ‖bvec N J - ⟪φ, bvec N J⟫_ℝ • φ‖ * Real.sqrt (kap0 N J) * x0l ≤
        ‖bvec N J - ⟪φ, bvec N J⟫_ℝ • φ‖ * Real.sqrt (kap0 N J) * |⟪eL N 0, φ⟫_ℝ| :=
      mul_le_mul_of_nonneg_left hx0 (mul_nonneg hbn (by linarith))
    have ha2 : Real.sqrt (kap1 N J) * ‖r‖ ≤ Real.sqrt (kap0 N J) * (Real.sqrt (kap1 N J) * ‖r‖) :=
      le_mul_of_one_le_left (mul_nonneg hk1n hr0n) hsk0
    linarith [hbK, hKn, ha1, ha2]
  have hG2 : ‖bvec N J - ⟪φ, bvec N J⟫_ℝ • φ‖ * x0l ≤ (Real.sqrt (kap1 N J) + (2 * J + rho2 J)) * ‖r‖ :=
    le_of_mul_le_mul_right hG1 (by linarith)
  have hG3 : (Real.sqrt (kap1 N J) + (2 * J + rho2 J)) * ‖r‖ ≤ (s1 + 2 * J + R) * (s1 * P + s2 * X) :=
    mul_le_mul (by linarith) hrn hr0n (by linarith [le_trans hk1n hs1])
  rw [le_div_iff₀ hx0l]
  linarith [hG2, hG3]

/-- ⟨φ, b⟩² ≥ 1 - ‖b - ⟨φ, b⟩φ‖² for a unit φ, since ‖b‖ ≥ ⟨e_0, b⟩ ≥ √κ_0 ≥ 1 -/
theorem e1_inner (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hk0 : 1 ≤ kap0 N J) (φ : Lp ℝ 2 (mu3 N)) (hφ1 : ‖φ‖ = 1) :
    1 - ‖bvec N J - ⟪φ, bvec N J⟫_ℝ • φ‖ ^ 2 ≤ ⟪φ, bvec N J⟫_ℝ ^ 2 := by
  have h1 := proj_sq φ (bvec N J) hφ1 ⟪φ, bvec N J⟫_ℝ
  have he0b : ⟪eL N 0, bvec N J⟫_ℝ = Real.sqrt (kap0 N J) * ⟪eL N 0, Vop N J (eL N 0)⟫_ℝ := by
    show ⟪eL N 0, Khalf N J (Vop N J (one N))⟫_ℝ = _
    rw [inner_eL_Khalf hN hJ, kap_zero hN, eL0_eq_one]
  have hV := inner_e0_Vop_e0 hN (J := J)
  have hsk0 : 1 ≤ Real.sqrt (kap0 N J) := by
    have h := Real.sqrt_le_sqrt hk0; rwa [Real.sqrt_one] at h
  have h2 : 1 ≤ ⟪eL N 0, bvec N J⟫_ℝ := by rw [he0b]; nlinarith
  have hcs := inner_e0_sq_le hN (bvec N J)
  nlinarith [h1, h2, hcs]

/-- ‖ε_L‖ ≤ (λ_2/λ_1)^p ‖b - ⟨φ_1, b⟩φ_1‖ / |⟨φ_1, b⟩|: each transfer step contracts the part orthogonal to φ_1 by λ_2 -/
theorem epsL_bound (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hb : 0 < |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ|) (ty : EType) (i : ℕ) :
    ‖epsL N J ty i‖ ≤ (lam N J 2 / lam N J 1) ^ pos ty i *
      (‖bvec N J - ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ • G2S4a.phi1 N J‖ / |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ|) := by
  have hg := S0op_good hN hJ
  have hl1 : 0 < dLam (S0op N J) 0 := lam1_pos hN hJ
  have hu : ⟪G2S4a.phi1 N J, (Top N J ^ pos ty i) (bvec N J)⟫_ℝ =
      dLam (S0op N J) 0 ^ pos ty i * ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ := u1_eq hN hJ ty i
  have hdiff : (Top N J ^ pos ty i) (bvec N J) -
      (dLam (S0op N J) 0 ^ pos ty i * ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ) • G2S4a.phi1 N J =
      (Top N J ^ pos ty i) (bvec N J - ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ • G2S4a.phi1 N J) := by
    rw [map_sub, map_smul, Top_pow_dPhi hN hJ 0, smul_smul, mul_comm (dLam (S0op N J) 0 ^ pos ty i)]
  have hbH : bvec N J - ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ • G2S4a.phi1 N J ∈ Hinv N :=
    (Hinv N).sub_mem (bvec_mem hN hJ) ((Hinv N).smul_mem _ (dPhi_mem hN hJ 0))
  have hne : G2S4a.phi1 N J ≠ 0 := fun h => by rw [h, inner_zero_left, abs_zero] at hb; exact lt_irrefl 0 hb
  have hbo : ∀ j < 1, ⟪dPhi (S0op N J) j, bvec N J - ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ • G2S4a.phi1 N J⟫_ℝ = 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hunit := inner_dPhi_self _ hg 0 hne
    rw [inner_sub_right, real_inner_smul_right, hunit, mul_one, sub_self]
  have hT := norm_Top_pow_le hN hJ 1 _ hbH hbo (pos ty i)
  have hpos : 0 < dLam (S0op N J) 0 ^ pos ty i * |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ| := mul_pos (pow_pos hl1 _) hb
  show ‖(⟪G2S4a.phi1 N J, (Top N J ^ pos ty i) (bvec N J)⟫_ℝ)⁻¹ •
    ((Top N J ^ pos ty i) (bvec N J) - ⟪G2S4a.phi1 N J, (Top N J ^ pos ty i) (bvec N J)⟫_ℝ • G2S4a.phi1 N J)‖ ≤
    (dLam (S0op N J) 1 / dLam (S0op N J) 0) ^ pos ty i *
      (‖bvec N J - ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ • G2S4a.phi1 N J‖ / |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ|)
  rw [hu, hdiff, norm_smul, norm_inv, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hl1]
  calc (dLam (S0op N J) 0 ^ pos ty i * |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ|)⁻¹ *
        ‖(Top N J ^ pos ty i) (bvec N J - ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ • G2S4a.phi1 N J)‖
      ≤ (dLam (S0op N J) 0 ^ pos ty i * |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ|)⁻¹ *
        (dLam (S0op N J) 1 ^ pos ty i * ‖bvec N J - ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ • G2S4a.phi1 N J‖) :=
        mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hpos.le)
    _ = (dLam (S0op N J) 1 / dLam (S0op N J) 0) ^ pos ty i *
        (‖bvec N J - ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ • G2S4a.phi1 N J‖ / |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ|) := by
        rw [div_pow]; field_simp

end G2S1W
