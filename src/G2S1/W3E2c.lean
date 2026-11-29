/-
G2S1.W3E2c (W3c;: generic tools for (E2) of Lemma A.4.
Q_w kills H_4 (so Q_w V e_0 = Q_w R_2 e_0); K^{1/2}h = √κ_0 h_0 e_0 + √κ_1 P_1h + K^{1/2}Q_w h on H; the three-term bound
‖Q_w V K^{1/2}h‖ ≤ √κ_0|h_0|ρ_2 + √κ_1(2J + ρ_2)‖P_1h‖ + e^{2J}√κ_2‖Q_w h‖ (§A.5 (E2)); ‖R_τK^{1/2}x‖ on H by levels; and
ũ = (R_τK^{1/2} - c_e K^{1/2})y/u¹₁ for the horizontal types, y the chain vector.
-/
import G2S1.W3E2b

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem Qw_of_H4 (hN : 2 ≤ N) (p : Lp ℝ 2 (mu3 N)) (hp : p ∈ H4 N) : Qw N p = 0 := by
  rw [← Pw_of_mem_H4 hN p hp, Qw_Pw hN]

theorem toL2_WC_eq (hN : 2 ≤ N) :
    toL2 (mu3 N) (WC N) = (Real.sqrt N)⁻¹ • (eL N 1 + eL N 3) := by
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < N by omega))).ne'
  have he1 : eL N 1 = Real.sqrt N • toL2 (mu3 N) (XC N) := by
    show toL2 (mu3 N) (eFn N 1) = _
    rw [show eFn N 1 = Real.sqrt N • XC N from rfl, map_smul]
  have he3 : eL N 3 = Real.sqrt N • toL2 (mu3 N) (YC N) := by
    show toL2 (mu3 N) (eFn N 3) = _
    rw [show eFn N 3 = Real.sqrt N • YC N from rfl, map_smul]
  rw [he1, he3, ← smul_add, smul_smul, inv_mul_cancel₀ hsN, one_smul, show WC N = XC N + YC N from rfl, map_add]

theorem WC_e0_mem (hN : 2 ≤ N) : mop (mu3 N) (WC N) (eL N 0) ∈ H4 N := by
  have h1 : mop (mu3 N) (WC N) (eL N 0) = toL2 (mu3 N) (WC N) := by
    rw [eL0_eq_one, one, ← toL2_mul, mul_one]
  rw [h1, toL2_WC_eq hN]
  exact (H4 N).smul_mem _ ((H4 N).add_mem (eL_mem_H4 1) (eL_mem_H4 3))

theorem Qw_Vop_e0 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) : ‖Qw N (Vop N J (eL N 0))‖ ≤ rho2 J := by
  rw [Vop_decomp, map_add, map_add, map_smul, Qw_of_H4 hN _ (eL_mem_H4 0), Qw_of_H4 hN _ (WC_e0_mem hN), smul_zero,
    zero_add, zero_add]
  refine (norm_Qw_le hN _).trans ((norm_mop_apply_le _ _).trans ?_)
  rw [(eL_orthonormal' hN).1 0, mul_one]
  exact norm_R2C_le hJ

theorem P1_mem_H4 (x : Lp ℝ 2 (mu3 N)) : Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0 ∈ H4 N :=
  (H4 N).sub_mem (Pw_mem_H4 x) ((H4 N).smul_mem _ (eL_mem_H4 0))

theorem P1_e0 (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : ⟪eL N 0, Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0⟫_ℝ = 0 := by
  rw [inner_sub_right, inner_eL_Pw hN, real_inner_smul_right, e0_inner_self hN]; ring

/-- K^{1/2}h = √κ_0 h_0 e_0 + √κ_1 P_1h + K^{1/2}Q_w h on H -/
theorem Khalf_split (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (h : Lp ℝ 2 (mu3 N)) (hh : h ∈ Hinv N) :
    Khalf N J h = (Real.sqrt (kap0 N J) * ⟪eL N 0, h⟫_ℝ) • eL N 0 +
      Real.sqrt (kap1 N J) • (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0) + Khalf N J (Qw N h) := by
  have hlev1 := Khalf_level1 hN hJ (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0) (P1_mem_H4 h) (P1_e0 hN h)
  have hsp : h = ⟪eL N 0, h⟫_ℝ • eL N 0 + (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0) + Qw N h := by
    have := Pw_add_Qw h hh
    calc h = Pw N h + Qw N h := this.symm
      _ = _ := by abel
  conv_lhs => rw [hsp]
  rw [map_add, map_add, map_smul, Khalf_e0 hN hJ, hlev1, smul_smul, mul_comm]

/-- **the three-term bound** of §A.5 (E2) -/
theorem Qw_V_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (h : Lp ℝ 2 (mu3 N)) (hh : h ∈ Hinv N) :
    ‖Qw N (Vop N J (Khalf N J h))‖ ≤ Real.sqrt (kap0 N J) * |⟪eL N 0, h⟫_ℝ| * rho2 J +
      Real.sqrt (kap1 N J) * ((2 * J + rho2 J) * ‖Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0‖) +
      Real.exp (2 * J) * (Real.sqrt (kap2 N J) * ‖Qw N h‖) := by
  rw [Khalf_split hN hJ h hh, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  have e2 : Qw N (Vop N J (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0)) =
      Qw N (Vop N J (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0) - (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0)) := by
    rw [map_sub (Qw N) (Vop N J (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0)) (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0),
      Qw_of_H4 hN _ (P1_mem_H4 h), sub_zero]
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Qw_Vop_e0 hN hJ.le) (by positivity)
  · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_Qw_le hN _).trans (Vop_sub_norm hJ.le _)) (Real.sqrt_nonneg _)
  · refine (norm_Qw_le hN _).trans (((Vop N J).le_opNorm _).trans ?_)
    exact mul_le_mul (norm_Vop_le hJ.le) (norm_Khalf_level2 hN hJ hJ1 _ (Qw_mem hN h) (Qw_orth hN h))
      (norm_nonneg _) (Real.exp_pos _).le

theorem norm_sq_e123 (hN : 2 ≤ N) (a b c : ℝ) :
    ‖a • eL N 1 + b • eL N 2 + c • eL N 3‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, eL_orthonormal hN]
  simp
  ring

theorem P1_eq (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0 =
    ⟪eL N 1, x⟫_ℝ • eL N 1 + ⟪eL N 2, x⟫_ℝ • eL N 2 + ⟪eL N 3, x⟫_ℝ • eL N 3 := by
  rw [Pw_apply, Fin.sum_univ_four]; abel

/-- ‖R_τK^{1/2} x‖ on H by levels -/
theorem RKhalf_norm_H (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (M C : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ i : Fin 4, i ≠ 0 → |cR N J τ (sIdx i)| ≤ M) (hC0 : 0 ≤ C)
    (hcoef : ∀ s : Fin 3 → ℕ, 4 ≤ s 0 + s 1 + s 2 → |cR N J τ s| ≤ C) (x : Lp ℝ 2 (mu3 N)) (hx : x ∈ Hinv N) :
    ‖RKhalf N J τ x‖ ≤ |cR N J τ (sIdx 0)| * |⟪eL N 0, x⟫_ℝ| + M * ‖Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0‖ +
      C * ‖Qw N x‖ := by
  have hsp : x = ⟪eL N 0, x⟫_ℝ • eL N 0 + (Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0) + Qw N x := by
    have := Pw_add_Qw x hx
    calc x = Pw N x + Qw N x := this.symm
      _ = _ := by abel
  have hQ := RKhalf_level2 hN hJ τ C hC0 hcoef (Qw N x) (Qw_mem hN x) (Qw_orth hN x)
  set x1 := ⟪eL N 1, x⟫_ℝ
  set x2 := ⟪eL N 2, x⟫_ℝ
  set x3 := ⟪eL N 3, x⟫_ℝ
  have hRP1 : RKhalf N J τ (Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0) =
      (cR N J τ (sIdx 1) * x1) • eL N 1 + (cR N J τ (sIdx 2) * x2) • eL N 2 + (cR N J τ (sIdx 3) * x3) • eL N 3 := by
    rw [P1_eq hN x, map_add, map_add, map_smul, map_smul, map_smul, RKhalf_eL hN hJ, RKhalf_eL hN hJ, RKhalf_eL hN hJ,
      smul_smul, smul_smul, smul_smul, mul_comm x1, mul_comm x2, mul_comm x3]
  have hP1n : ‖Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0‖ ^ 2 = x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
    rw [P1_eq hN x, norm_sq_e123 hN]
  have hRn : ‖RKhalf N J τ (Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0)‖ ≤ M * ‖Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0‖ := by
    have h2 : ‖RKhalf N J τ (Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0)‖ ^ 2 ≤ (M * ‖Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0‖) ^ 2 := by
      rw [hRP1, norm_sq_e123 hN, mul_pow M, hP1n]
      have m1 := hM 1 (by decide)
      have m2 := hM 2 (by decide)
      have m3 := hM 3 (by decide)
      have q1 : (cR N J τ (sIdx 1)) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) m1 2
      have q2 : (cR N J τ (sIdx 2)) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) m2 2
      have q3 : (cR N J τ (sIdx 3)) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) m3 2
      nlinarith [mul_le_mul_of_nonneg_right q1 (sq_nonneg x1), mul_le_mul_of_nonneg_right q2 (sq_nonneg x2),
        mul_le_mul_of_nonneg_right q3 (sq_nonneg x3)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have hR0 : ‖RKhalf N J τ (⟪eL N 0, x⟫_ℝ • eL N 0)‖ = |cR N J τ (sIdx 0)| * |⟪eL N 0, x⟫_ℝ| := by
    rw [map_smul, RKhalf_eL hN hJ, smul_smul, norm_smul, (eL_orthonormal' hN).1 0, mul_one, Real.norm_eq_abs, abs_mul,
      mul_comm]
  conv_lhs => rw [hsp]
  rw [map_add, map_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hR0.le hRn)) hQ)

/-- ũ for the horizontal types: (R_τK^{1/2} - c_e K^{1/2}) y / u¹₁ with y the chain vector -/
theorem uTil_hor_eq (ty : EType) (τ : Fin 3) (i : ℕ) (hL1 : L1 N J ty i = Khalf N J (chainVec N J i))
    (hLE : LE N J ty i = RKhalf N J τ (chainVec N J i)) :
    uTil N J ty i = (⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ)⁻¹ •
      (RKhalf N J τ (chainVec N J i) - (⟪G2S4a.phi1 N J, RKhalf N J τ (chainVec N J i)⟫_ℝ /
        ⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ) • Khalf N J (chainVec N J i)) := by
  unfold uTil uT
  rw [hL1, hLE]

theorem L1_t (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) : L1 N J EType.t i = Khalf N J (chainVec N J i) := by
  show (Top N J ^ pos EType.t i) (bvec N J) = _
  rw [Khalf_chainVec hN hJ]; rfl

theorem L1_h (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) : L1 N J EType.h i = Khalf N J (chainVec N J i) := by
  show (Top N J ^ pos EType.h i) (bvec N J) = _
  rw [Khalf_chainVec hN hJ]; rfl

theorem L1_bb (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) : L1 N J EType.bb i = Khalf N J (chainVec N J i) := by
  show (Top N J ^ pos EType.bb i) (bvec N J) = _
  rw [Khalf_chainVec hN hJ]; rfl

/-- the chain vector one step on: y_{i+1} = V K^{1/2} T^i b -/
theorem chainVec_succ' (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) :
    chainVec N J (i + 1) = Vop N J (Khalf N J ((Top N J ^ i) (bvec N J))) := by
  rw [← Khalf_chainVec hN hJ]
  show ((Vop N J ∘L Kop N J) ^ (i + 1)) (Vop N J (one N)) = _
  rw [pow_apply_succ, ContinuousLinearMap.comp_apply]
  show Vop N J (Kop N J (chainVec N J i)) = _
  rw [← Khalf_comp_Khalf hN hJ]
  rfl

/-- T^m b = u (φ_1 + ε) with u = λ_1^m⟨φ_1, b⟩ and ε ⊥ φ_1, ‖ε‖ the (E1) quantity at position m -/
theorem Tpow_b_split (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m : ℕ) (hb : ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ ≠ 0) :
    (Top N J ^ m) (bvec N J) = (dLam (S0op N J) 0 ^ m * ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ) •
      (G2S4a.phi1 N J + epsL N J EType.t m) := by
  have hu : ⟪G2S4a.phi1 N J, (Top N J ^ m) (bvec N J)⟫_ℝ = dLam (S0op N J) 0 ^ m * ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ :=
    u1_eq hN hJ EType.t m
  have hu0 : ⟪G2S4a.phi1 N J, (Top N J ^ m) (bvec N J)⟫_ℝ ≠ 0 := by
    rw [hu]; exact mul_ne_zero (pow_ne_zero _ (lam1_pos hN hJ).ne') hb
  have h := L1_decomp (G2S4a.phi1 N J) ((Top N J ^ m) (bvec N J)) hu0
  rw [smul_add, ← hu]
  exact h

end G2S1W
