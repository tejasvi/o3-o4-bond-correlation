/-
G2S1.W3C7a (W3e;: ‖QT_{XY}P‖ for (C7), the same interior column (§A.6 "Same column";
p16b l.2928 at N = 4 and the table l.2957 at N = 3): ‖QT_{XY}P‖ ≤ 0.0134J² (N = 4) and ≤ 0.0253J² (N = 3).
For p ∈ H_4: K^{1/2}p = √κ_0p_0e_0 + √κ_1P_1p and QT_{XY}p = K^{1/2}Q(XYVK^{1/2}p), with K^{1/2} ≤ √κ_2 on levels ≥ 2.
XYVe_0 = V(XY), ‖Q(XY)‖² = EX²Y² - ⟨e_101, XY⟩² = 1/N² - 1/N³ (column moments at J = 0), ‖V(XY) - XY‖ ≤ (2J + ρ_2)/N;
the P_1 part is at most √κ_1e^{2J}‖P_1p‖; Cauchy-Schwarz over (p_0, ‖P_1p‖). No the authors box is needed.
-/
import G2S1.W3E3b

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- the column moments of XY at J = 0 -/
theorem mom_XY (hN : 2 ≤ N) :
    ∫ x, (Xf x * Yf x) ^ 2 ∂(mu3 N) = 1 / N * (1 / N) ∧
    ∫ x, Xf x * Yf x ∂(mu3 N) = 0 ∧
    ∫ x, Xf x * (Xf x * Yf x) ∂(mu3 N) = 0 ∧
    ∫ x, Zf x * (Xf x * Yf x) ∂(mu3 N) = 1 / N * (1 / N) ∧
    ∫ x, Yf x * (Xf x * Yf x) ∂(mu3 N) = 0 := by
  have hN0 : 0 < N := by omega
  have m1 := momJ_one_J0 hN0
  have m2 := momJ_two_J0 hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : ∀ x : Col N, (Xf x * Yf x) ^ 2 = Xf x ^ 2 * Yf x ^ 2 * Zf x ^ 0 := fun x => by ring
    simp only [e]; rw [col0 hN 2 2 0 (by norm_num)]; simp only [colVal, m2]
  · have e : ∀ x : Col N, Xf x * Yf x = Xf x ^ 1 * Yf x ^ 1 * Zf x ^ 0 := fun x => by ring
    simp only [e]; rw [col0 hN 1 1 0 (by norm_num)]; simp only [colVal, m1, mul_zero]
  · have e : ∀ x : Col N, Xf x * (Xf x * Yf x) = Xf x ^ 2 * Yf x ^ 1 * Zf x ^ 0 := fun x => by ring
    simp only [e]; rw [col0 hN 2 1 0 (by norm_num)]; simp only [colVal, m1, mul_zero]
  · have e : ∀ x : Col N, Zf x * (Xf x * Yf x) = Xf x ^ 1 * Yf x ^ 1 * Zf x ^ 1 := fun x => by ring
    simp only [e]; rw [col0 hN 1 1 1 (by norm_num)]; simp only [colVal, m2]
  · have e : ∀ x : Col N, Yf x * (Xf x * Yf x) = Xf x ^ 1 * Yf x ^ 2 * Zf x ^ 0 := fun x => by ring
    simp only [e]; rw [col0 hN 1 2 0 (by norm_num)]; simp only [colVal, m1, zero_mul]

theorem XY_mem (hN : 2 ≤ N) : toL2 (mu3 N) (XC N * YC N) ∈ Hinv N :=
  toL2_mem_Hinv _ (fun A x => by
    show Xf (rotC A x) * Yf (rotC A x) = Xf x * Yf x
    rw [Xf_rot, Yf_rot])

theorem norm_XY (hN : 2 ≤ N) : ‖toL2 (mu3 N) (XC N * YC N)‖ = 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h := norm_toL2_sq (XC N * YC N)
  obtain ⟨h1, -⟩ := mom_XY hN
  have e : ∫ x, (XC N * YC N) x ^ 2 ∂(mu3 N) = ∫ x, (Xf x * Yf x) ^ 2 ∂(mu3 N) := rfl
  rw [e, h1] at h
  have h2 : ‖toL2 (mu3 N) (XC N * YC N)‖ ^ 2 = (1 / N) ^ 2 := by rw [h]; ring
  rw [← Real.sqrt_sq (norm_nonneg (toL2 (mu3 N) (XC N * YC N))), h2, Real.sqrt_sq (by positivity)]

/-- **‖Q_w(XY)‖² = 1/N² - 1/N³** -/
theorem Qw_XY_sq (hN : 2 ≤ N) :
    ‖Qw N (toL2 (mu3 N) (XC N * YC N))‖ ^ 2 = 1 / N * (1 / N) - 1 / N * (1 / N) * (1 / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hvH := XY_mem hN
  have h0 : ⟪Pw N (toL2 (mu3 N) (XC N * YC N)), Qw N (toL2 (mu3 N) (XC N * YC N))⟫_ℝ = 0 :=
    inner_H4_orth hN _ _ (Pw_mem_H4 _) (Qw_orth hN _)
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [Pw_add_Qw _ hvH] at hpy
  have hPn := norm_Pw_sq hN (toL2 (mu3 N) (XC N * YC N))
  rw [Fin.sum_univ_four] at hPn
  obtain ⟨hn, he0, he1, he2, he3⟩ := mom_XY hN
  have hv2 : ‖toL2 (mu3 N) (XC N * YC N)‖ ^ 2 = 1 / N * (1 / N) := by
    rw [norm_toL2_sq]; exact hn
  have i0 : ⟪eL N 0, toL2 (mu3 N) (XC N * YC N)⟫_ℝ = 0 := by
    rw [inner_eL_toL2]
    have e : ∀ x : Col N, eFn N 0 x * (XC N * YC N) x = Xf x * Yf x := fun x => by
      show 1 * (Xf x * Yf x) = _; ring
    simp only [e]; exact he0
  have i1 : ⟪eL N 1, toL2 (mu3 N) (XC N * YC N)⟫_ℝ = 0 := by
    rw [inner_eL_toL2]
    have e : ∀ x : Col N, eFn N 1 x * (XC N * YC N) x = Real.sqrt N * (Xf x * (Xf x * Yf x)) := fun x => by
      show Real.sqrt N * Xf x * (Xf x * Yf x) = _; ring
    simp only [e]; rw [integral_const_mul, he1, mul_zero]
  have i2 : ⟪eL N 2, toL2 (mu3 N) (XC N * YC N)⟫_ℝ = Real.sqrt N * (1 / N * (1 / N)) := by
    rw [inner_eL_toL2]
    have e : ∀ x : Col N, eFn N 2 x * (XC N * YC N) x = Real.sqrt N * (Zf x * (Xf x * Yf x)) := fun x => by
      show Real.sqrt N * Zf x * (Xf x * Yf x) = _; ring
    simp only [e]; rw [integral_const_mul, he2]
  have i3 : ⟪eL N 3, toL2 (mu3 N) (XC N * YC N)⟫_ℝ = 0 := by
    rw [inner_eL_toL2]
    have e : ∀ x : Col N, eFn N 3 x * (XC N * YC N) x = Real.sqrt N * (Yf x * (Xf x * Yf x)) := fun x => by
      show Real.sqrt N * Yf x * (Xf x * Yf x) = _; ring
    simp only [e]; rw [integral_const_mul, he3, mul_zero]
  rw [i0, i1, i2, i3] at hPn
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hNa : (N : ℝ) * (1 / N) = 1 := by field_simp
  have hP : ‖Pw N (toL2 (mu3 N) (XC N * YC N))‖ ^ 2 = 1 / N * (1 / N) * (1 / N) := by
    rw [hPn]
    have h3 : (Real.sqrt N * (1 / N * (1 / N))) ^ 2 = (N : ℝ) * (1 / N) * (1 / N * (1 / N) * (1 / N)) := by
      rw [mul_pow, hsN]; ring
    rw [h3, hNa]; ring
  linarith [hpy, hv2, hP]

/-- ‖Q_w(XYVe_0)‖ ≤ √(1/N² - 1/N³) + (2J + ρ_2)/N -/
theorem Qw_XYV_e0 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) :
    ‖Qw N (XYVop N J (eL N 0))‖ ≤
      Real.sqrt (1 / N * (1 / N) - 1 / N * (1 / N) * (1 / N)) + (2 * J + rho2 J) * (1 / N) := by
  have h1 : XYVop N J (eL N 0) = Vop N J (toL2 (mu3 N) (XC N * YC N)) := by
    show mop (mu3 N) (vJ N J * XC N * YC N) (eL N 0) = mop (mu3 N) (vJ N J) (toL2 (mu3 N) (XC N * YC N))
    rw [eL0_eq_one, one, ← toL2_mul, mul_one, mul_assoc, toL2_mul]
  have hsplit : Qw N (Vop N J (toL2 (mu3 N) (XC N * YC N))) = Qw N (toL2 (mu3 N) (XC N * YC N)) +
      Qw N (Vop N J (toL2 (mu3 N) (XC N * YC N)) - toL2 (mu3 N) (XC N * YC N)) := by
    rw [map_sub]; abel
  rw [h1, hsplit]
  refine (norm_add_le _ _).trans (add_le_add (Real.le_sqrt_of_sq_le (le_of_eq (Qw_XY_sq hN))) ?_)
  refine (norm_Qw_le hN _).trans ((Vop_sub_norm hJ _).trans (le_of_eq ?_))
  rw [norm_XY hN]

/-- **‖QT_{XY}P‖ on H_4**: ‖Q_wT_{XY}p‖ ≤ √κ_2 (κ_0A² + κ_1e^{4J})^{1/2}‖p‖ with A ≥ ‖Q_w(XYVe_0)‖ -/
theorem Qw_TXY_H4 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (A : ℝ)
    (hA : ‖Qw N (XYVop N J (eL N 0))‖ ≤ A) (p : Lp ℝ 2 (mu3 N)) (hp : p ∈ H4 N) :
    ‖Qw N (TXY N J p)‖ ≤ Real.sqrt (kap2 N J) *
      (Real.sqrt (kap0 N J * A ^ 2 + kap1 N J * Real.exp (2 * J) ^ 2) * ‖p‖) := by
  have hpH : p ∈ Hinv N := by rw [← Pw_of_mem_H4 hN p hp]; exact Pw_mem hN p
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = ⟪eL N 0, p⟫_ℝ := ⟨_, rfl⟩
  have hp1H4 : p - p0 • eL N 0 ∈ H4 N := (H4 N).sub_mem hp ((H4 N).smul_mem _ (eL_mem_H4 0))
  have hp1e : ⟪eL N 0, p - p0 • eL N 0⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, e0_inner_self hN, hp0]; ring
  have hK : Khalf N J p = (Real.sqrt (kap0 N J) * p0) • eL N 0 + Real.sqrt (kap1 N J) • (p - p0 • eL N 0) := by
    have hsp : p = p0 • eL N 0 + (p - p0 • eL N 0) := by abel
    conv_lhs => rw [hsp]
    rw [map_add, map_smul, Khalf_e0 hN hJ, Khalf_level1 hN hJ _ hp1H4 hp1e, smul_smul, mul_comm]
  have hrot : ∀ (A' : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N), (XC N * YC N) (rotC A' x) = (XC N * YC N) x :=
    fun A' x => by
      show Xf (rotC A' x) * Yf (rotC A' x) = Xf x * Yf x
      rw [Xf_rot, Yf_rot]
  have hw : XYVop N J (Khalf N J p) ∈ Hinv N := by
    have e : XYVop N J (Khalf N J p) = mop (mu3 N) (vJ N J * (XC N * YC N)) (Khalf N J p) := by
      show mop (mu3 N) (vJ N J * XC N * YC N) (Khalf N J p) = _
      rw [mul_assoc]
    rw [e]; exact mopIns_mem J _ hrot _ (Khalf_mem hN hJ _ hpH)
  have hv : ‖vJ N J * XC N * YC N‖ ≤ Real.exp (2 * J) := by
    refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun x => ?_
    show ‖Real.exp (J * (Xf x + Yf x)) * Xf x * Yf x‖ ≤ Real.exp (2 * J)
    have h1 := abs_dot_le (x 0) (x 1)
    have h2 := abs_dot_le (x 1) (x 2)
    unfold Xf Yf
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (J * (dot (x 0) (x 1) + dot (x 1) (x 2))) ≤ Real.exp (2 * J) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_le.mp h1, abs_le.mp h2])
    calc Real.exp (J * (dot (x 0) (x 1) + dot (x 1) (x 2))) * |dot (x 0) (x 1)| * |dot (x 1) (x 2)|
        ≤ Real.exp (2 * J) * 1 * 1 :=
          mul_le_mul (mul_le_mul he h1 (abs_nonneg _) (Real.exp_pos _).le) h2 (abs_nonneg _) (by positivity)
      _ = Real.exp (2 * J) := by ring
  show ‖Qw N (Khalf N J (XYVop N J (Khalf N J p)))‖ ≤ _
  rw [Qw_Khalf hN hJ _ hw]
  refine (norm_Khalf_level2 hN hJ hJ1 _ (Qw_mem hN _) (Qw_orth hN _)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [hK, map_add (XYVop N J), map_smul (XYVop N J), map_smul (XYVop N J), map_add (Qw N), map_smul (Qw N),
    map_smul (Qw N)]
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have t1 : ‖(Real.sqrt (kap0 N J) * p0) • Qw N (XYVop N J (eL N 0))‖ ≤ Real.sqrt (kap0 N J) * A * |p0| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := mul_le_mul_of_nonneg_left hA (mul_nonneg (Real.sqrt_nonneg (kap0 N J)) (abs_nonneg p0))
    linarith
  have t2 : ‖Real.sqrt (kap1 N J) • Qw N (XYVop N J (p - p0 • eL N 0))‖ ≤
      Real.sqrt (kap1 N J) * Real.exp (2 * J) * ‖p - p0 • eL N 0‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_Qw_le hN _).trans ?_) (Real.sqrt_nonneg _)
    show ‖mop (mu3 N) (vJ N J * XC N * YC N) (p - p0 • eL N 0)‖ ≤ _
    exact (norm_mop_apply_le _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have hnp : ‖p‖ = Real.sqrt (|p0| ^ 2 + ‖p - p0 • eL N 0‖ ^ 2) := by
    have h0 : ⟪p0 • eL N 0, p - p0 • eL N 0⟫_ℝ = 0 := by rw [real_inner_smul_left, hp1e, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    have hs : p0 • eL N 0 + (p - p0 • eL N 0) = p := by abel
    rw [hs, norm_smul, Real.norm_eq_abs, (eL_orthonormal' hN).1 0, mul_one] at h
    have h2 : ‖p‖ ^ 2 = |p0| ^ 2 + ‖p - p0 • eL N 0‖ ^ 2 := by nlinarith [h]
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  have hκ0 : 0 ≤ kap0 N J := by unfold kap0; exact pow_nonneg (kConc_pos hN 0 hJ).le 3
  have hκ1 : 0 ≤ kap1 N J := by
    unfold kap1; exact mul_nonneg (sq_nonneg _) (kConc_pos hN 0 hJ).le
  have hCS : Real.sqrt (kap0 N J) * A * |p0| + Real.sqrt (kap1 N J) * Real.exp (2 * J) * ‖p - p0 • eL N 0‖ ≤
      Real.sqrt (kap0 N J * A ^ 2 + kap1 N J * Real.exp (2 * J) ^ 2) * ‖p‖ := by
    have ha : (Real.sqrt (kap0 N J) * A) ^ 2 = kap0 N J * A ^ 2 := by rw [mul_pow, Real.sq_sqrt hκ0]
    have hc : (Real.sqrt (kap1 N J) * Real.exp (2 * J)) ^ 2 = kap1 N J * Real.exp (2 * J) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hκ1]
    have key : Real.sqrt (kap0 N J) * A * |p0| + Real.sqrt (kap1 N J) * Real.exp (2 * J) * ‖p - p0 • eL N 0‖ ≤
        Real.sqrt ((Real.sqrt (kap0 N J) * A) ^ 2 + (Real.sqrt (kap1 N J) * Real.exp (2 * J)) ^ 2) *
          Real.sqrt (|p0| ^ 2 + ‖p - p0 • eL N 0‖ ^ 2) := by
      rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (Real.sqrt (kap0 N J) * A * ‖p - p0 • eL N 0‖ -
        Real.sqrt (kap1 N J) * Real.exp (2 * J) * |p0|)]
    rw [ha, hc, ← hnp] at key
    exact key
  exact (norm_add_le _ _).trans ((add_le_add t1 t2).trans hCS)

/-- **‖QT_{XY}P‖ ≤ 0.0253J² at N = 3** (the §A.8 table value) -/
theorem Qw_TXY_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (p : Lp ℝ 2 (mu3 3)) (hp : p ∈ H4 3) :
    ‖Qw 3 (TXY 3 J p)‖ ≤ 253 / 10000 * J ^ 2 * ‖p‖ := by
  have hN : 2 ≤ 3 := by norm_num
  have hJ' : J ≤ 1 := by linarith
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hρ := rho2_le hJ.le hJ1
  have hρ' : rho2 J ≤ 20178 / 10000 * J ^ 2 := by nlinarith
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  have hs2 := skap2_N3 hJ hJ1
  obtain ⟨-, hK⟩ := kbounds3 hJ hJ1
  have hU0 := hK 0 (by norm_num)
  have hU1 := hK 1 (by norm_num)
  simp only [K3] at hU0 hU1
  have k0 := (kConc_pos hN 0 hJ).le
  have k1 := (kConc_pos hN 1 hJ).le
  have hk0 : kap0 3 J ≤ (1000017 / 1000000) ^ 3 := pow_le_pow_left₀ k0 hU0 3
  have hk1 : kap1 3 J ≤ (33334 / 100000 * J) ^ 2 * (1000017 / 1000000) :=
    mul_le_mul (pow_le_pow_left₀ k1 hU1 2) hU0 k0 (sq_nonneg _)
  have hq : Real.sqrt (1 / ((3 : ℕ) : ℝ) * (1 / ((3 : ℕ) : ℝ)) - 1 / ((3 : ℕ) : ℝ) * (1 / ((3 : ℕ) : ℝ)) *
      (1 / ((3 : ℕ) : ℝ))) ≤ 27217 / 100000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hB : (2 * J + rho2 J) * (1 / ((3 : ℕ) : ℝ)) ≤ 6734 / 1000000 := by
    have e : (1 / ((3 : ℕ) : ℝ)) = 1 / 3 := by norm_num
    rw [e]; nlinarith
  have hA := Qw_XYV_e0 hN hJ.le
  have hA0 := (norm_nonneg _).trans hA
  have hAu : Real.sqrt (1 / ((3 : ℕ) : ℝ) * (1 / ((3 : ℕ) : ℝ)) - 1 / ((3 : ℕ) : ℝ) * (1 / ((3 : ℕ) : ℝ)) *
      (1 / ((3 : ℕ) : ℝ))) + (2 * J + rho2 J) * (1 / ((3 : ℕ) : ℝ)) ≤ 27891 / 100000 := by linarith
  have hmain := Qw_TXY_H4 hN hJ hJ' _ hA p hp
  have hsq : Real.sqrt (kap0 3 J * (Real.sqrt (1 / ((3 : ℕ) : ℝ) * (1 / ((3 : ℕ) : ℝ)) -
      1 / ((3 : ℕ) : ℝ) * (1 / ((3 : ℕ) : ℝ)) * (1 / ((3 : ℕ) : ℝ))) + (2 * J + rho2 J) * (1 / ((3 : ℕ) : ℝ))) ^ 2 +
      kap1 3 J * Real.exp (2 * J) ^ 2) ≤ 279 / 1000 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have a1 := pow_le_pow_left₀ hA0 hAu 2
    have a2 := pow_le_pow_left₀ (Real.exp_pos (2 * J)).le he 2
    have a3 := mul_le_mul hk0 a1 (sq_nonneg _) (by positivity)
    have a4 := mul_le_mul hk1 a2 (sq_nonneg _) (by positivity)
    nlinarith [a3, a4, hJ2]
  calc ‖Qw 3 (TXY 3 J p)‖ ≤ _ := hmain
    _ ≤ 8704 / 100000 * J ^ 2 * (279 / 1000 * ‖p‖) :=
        mul_le_mul hs2 (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)) (by positivity) (by positivity)
    _ = 2428416 / 100000000 * (J ^ 2 * ‖p‖) := by ring
    _ ≤ 253 / 10000 * J ^ 2 * ‖p‖ := by nlinarith [mul_nonneg (sq_nonneg J) (norm_nonneg p)]

/-- **‖QT_{XY}P‖ ≤ 0.0134J² at N = 4** (p16b l.2928) -/
theorem Qw_TXY_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (p : Lp ℝ 2 (mu3 4)) (hp : p ∈ H4 4) :
    ‖Qw 4 (TXY 4 J p)‖ ≤ 134 / 10000 * J ^ 2 * ‖p‖ := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ' : J ≤ 1 := by linarith
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hρ := rho2_le hJ.le hJ1
  have hρ' : rho2 J ≤ 20178 / 10000 * J ^ 2 := by nlinarith
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  obtain ⟨-, -, -, -, hs2⟩ := kap_facts4 hJ hJ1
  obtain ⟨-, hK⟩ := kbounds4 hJ hJ1
  have hU0 := hK 0 (by norm_num)
  have hU1 := hK 1 (by norm_num)
  simp only [K4] at hU0 hU1
  have k0 := (kConc_pos hN 0 hJ).le
  have k1 := (kConc_pos hN 1 hJ).le
  have hk0 : kap0 4 J ≤ (1000013 / 1000000) ^ 3 := pow_le_pow_left₀ k0 hU0 3
  have hk1 : kap1 4 J ≤ (250003 / 1000000 * J) ^ 2 * (1000013 / 1000000) :=
    mul_le_mul (pow_le_pow_left₀ k1 hU1 2) hU0 k0 (sq_nonneg _)
  have hq : Real.sqrt (1 / ((4 : ℕ) : ℝ) * (1 / ((4 : ℕ) : ℝ)) - 1 / ((4 : ℕ) : ℝ) * (1 / ((4 : ℕ) : ℝ)) *
      (1 / ((4 : ℕ) : ℝ))) ≤ 216507 / 1000000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hB : (2 * J + rho2 J) * (1 / ((4 : ℕ) : ℝ)) ≤ 505050 / 100000000 := by
    have e : (1 / ((4 : ℕ) : ℝ)) = 1 / 4 := by norm_num
    rw [e]; nlinarith
  have hA := Qw_XYV_e0 hN hJ.le
  have hA0 := (norm_nonneg _).trans hA
  have hAu : Real.sqrt (1 / ((4 : ℕ) : ℝ) * (1 / ((4 : ℕ) : ℝ)) - 1 / ((4 : ℕ) : ℝ) * (1 / ((4 : ℕ) : ℝ)) *
      (1 / ((4 : ℕ) : ℝ))) + (2 * J + rho2 J) * (1 / ((4 : ℕ) : ℝ)) ≤ 221558 / 1000000 := by linarith
  have hmain := Qw_TXY_H4 hN hJ hJ' _ hA p hp
  have hsq : Real.sqrt (kap0 4 J * (Real.sqrt (1 / ((4 : ℕ) : ℝ) * (1 / ((4 : ℕ) : ℝ)) -
      1 / ((4 : ℕ) : ℝ) * (1 / ((4 : ℕ) : ℝ)) * (1 / ((4 : ℕ) : ℝ))) + (2 * J + rho2 J) * (1 / ((4 : ℕ) : ℝ))) ^ 2 +
      kap1 4 J * Real.exp (2 * J) ^ 2) ≤ 2216 / 10000 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have a1 := pow_le_pow_left₀ hA0 hAu 2
    have a2 := pow_le_pow_left₀ (Real.exp_pos (2 * J)).le he 2
    have a3 := mul_le_mul hk0 a1 (sq_nonneg _) (by positivity)
    have a4 := mul_le_mul hk1 a2 (sq_nonneg _) (by positivity)
    nlinarith [a3, a4, hJ2]
  calc ‖Qw 4 (TXY 4 J p)‖ ≤ _ := hmain
    _ ≤ J ^ 2 / 19 * (2216 / 10000 * ‖p‖) :=
        mul_le_mul hs2 (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)) (by positivity) (by positivity)
    _ = 2216 / 190000 * (J ^ 2 * ‖p‖) := by ring
    _ ≤ 134 / 10000 * J ^ 2 * ‖p‖ := by nlinarith [mul_nonneg (sq_nonneg J) (norm_nonneg p)]

end G2S1W
