/-
G2S1.W3E2g (W3c;: generic tools for (E2) of Lemma A.4, vertical types.
ũ = K^{1/2}(X - c_e)V K^{1/2}h/u¹₁ with h = T^i b, so ‖Q_wũ‖ ≤ √κ_2‖Q_w((X - c_e)V K^{1/2}h)‖/|u¹₁|. The main term is
J Q_w(WX) with ‖Q_w(WX)‖² ≤ 1/N - 1/N³: column moments at J = 0 (E X⁴ ≤ E X² = 1/N, E X³Y = 0, E X²Y² = 1/N²) and the
components 1/N and N^{-3/2} of WX on e_0 and e_101 (§A.5 (E2); the paper uses ‖WX‖, this subtracts the four-state part).
-/
import G2S1.W3E2f

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem momJ4_le (hN : 2 ≤ N) : momJ N 4 0 ≤ 1 / (N : ℝ) := by
  rw [← momJ_two_J0 hN]
  have hN0 : 0 < N := by omega
  simp only [momJ, dif_pos hN0, zero_mul, Real.exp_zero, mul_one]
  refine integral_mono (w1_integrable hN0 ((w1_coord_cont _).pow 4)) (w1_integrable hN0 ((w1_coord_cont _).pow 2))
    fun σ => ?_
  have h1 : ((σ : Amb N) ⟨0, hN0⟩) * ((σ : Amb N) ⟨0, hN0⟩) ≤ 1 := by
    rw [← sum_sq_coord σ]
    exact Finset.single_le_sum (f := fun i => (σ : Amb N) i * (σ : Amb N) i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ _)
  show ((σ : Amb N) ⟨0, hN0⟩) ^ 4 ≤ ((σ : Amb N) ⟨0, hN0⟩) ^ 2
  nlinarith [sq_nonneg ((σ : Amb N) ⟨0, hN0⟩)]

theorem col0 (hN : 2 ≤ N) (p q r : ℕ) (hr : r ≤ 2) :
    ∫ x, Xf x ^ p * Yf x ^ q * Zf x ^ r ∂(mu3 N) = colVal N 0 p q r := by
  have h := col_mom hN 0 p q r hr
  simp only [zero_mul, Real.exp_zero, mul_one] at h
  exact h

theorem norm_toL2_sq (g : C(Col N, ℝ)) : ‖toL2 (mu3 N) g‖ ^ 2 = ∫ x, g x ^ 2 ∂(mu3 N) := by
  rw [← real_inner_self_eq_norm_sq, inner_toL2_left]
  exact integral_congr_ae ((toL2_ae (mu3 N) g).mono fun x hx => by beta_reduce; rw [hx]; ring)

theorem mom_WX (hN : 2 ≤ N) :
    ∫ x, ((Xf x + Yf x) * Xf x) ^ 2 ∂(mu3 N) ≤ 1 / N + 1 / N * (1 / N) ∧
    ∫ x, (Xf x + Yf x) * Xf x ∂(mu3 N) = 1 / N ∧
    ∫ x, Zf x * ((Xf x + Yf x) * Xf x) ∂(mu3 N) = 1 / N * (1 / N) := by
  have hN0 : 0 < N := by omega
  have m0 := momJ_zero_J0 hN0
  have m1 := momJ_one_J0 hN0
  have m2 := momJ_two_J0 hN
  have m4 := momJ4_le hN
  have cX : Continuous (Xf : Col N → ℝ) := continuous_Xf
  have cY : Continuous (Yf : Col N → ℝ) := continuous_Yf
  have cZ : Continuous (Zf : Col N → ℝ) := continuous_Zf
  have I : ∀ p q r : ℕ, Integrable (fun x : Col N => Xf x ^ p * Yf x ^ q * Zf x ^ r) (mu3 N) := fun p q r =>
    integrable_of_continuous_compact _ (((cX.pow p).mul (cY.pow q)).mul (cZ.pow r))
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ x : Col N, ((Xf x + Yf x) * Xf x) ^ 2 = Xf x ^ 4 * Yf x ^ 0 * Zf x ^ 0 +
        2 * (Xf x ^ 3 * Yf x ^ 1 * Zf x ^ 0) + Xf x ^ 2 * Yf x ^ 2 * Zf x ^ 0 := fun x => by ring
    simp only [e]
    have i2' : Integrable (fun x : Col N => 2 * (Xf x ^ 3 * Yf x ^ 1 * Zf x ^ 0)) (mu3 N) := (I 3 1 0).const_mul 2
    have i12 : Integrable (fun x : Col N => Xf x ^ 4 * Yf x ^ 0 * Zf x ^ 0 + 2 * (Xf x ^ 3 * Yf x ^ 1 * Zf x ^ 0))
        (mu3 N) := (I 4 0 0).add i2'
    rw [integral_add i12 (I 2 2 0), integral_add (I 4 0 0) i2',
      integral_const_mul, col0 hN 4 0 0 (by norm_num), col0 hN 3 1 0 (by norm_num), col0 hN 2 2 0 (by norm_num)]
    simp only [colVal, m0, m1, m2, mul_zero, mul_one]
    linarith
  · have e : ∀ x : Col N, (Xf x + Yf x) * Xf x = Xf x ^ 2 * Yf x ^ 0 * Zf x ^ 0 + Xf x ^ 1 * Yf x ^ 1 * Zf x ^ 0 :=
      fun x => by ring
    simp only [e]
    rw [integral_add (I 2 0 0) (I 1 1 0), col0 hN 2 0 0 (by norm_num), col0 hN 1 1 0 (by norm_num)]
    simp only [colVal, m0, m1, m2, mul_zero, mul_one, add_zero]
  · have e : ∀ x : Col N, Zf x * ((Xf x + Yf x) * Xf x) = Xf x ^ 2 * Yf x ^ 0 * Zf x ^ 1 + Xf x ^ 1 * Yf x ^ 1 * Zf x ^ 1 :=
      fun x => by ring
    simp only [e]
    rw [integral_add (I 2 0 1) (I 1 1 1), col0 hN 2 0 1 (by norm_num), col0 hN 1 1 1 (by norm_num)]
    simp only [colVal, m0, m1, m2, mul_zero, zero_add]

theorem WX_mem (hN : 2 ≤ N) : toL2 (mu3 N) (WC N * XC N) ∈ Hinv N :=
  toL2_mem_Hinv _ (fun A x => by
    show (Xf (rotC A x) + Yf (rotC A x)) * Xf (rotC A x) = (Xf x + Yf x) * Xf x
    rw [Xf_rot, Yf_rot])

/-- **‖Q_w(WX)‖² ≤ 1/N - 1/N³** -/
theorem Qw_WX_sq (hN : 2 ≤ N) :
    ‖Qw N (toL2 (mu3 N) (WC N * XC N))‖ ^ 2 ≤ 1 / N - 1 / N * (1 / N) * (1 / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hvH := WX_mem hN
  have h0 : ⟪Pw N (toL2 (mu3 N) (WC N * XC N)), Qw N (toL2 (mu3 N) (WC N * XC N))⟫_ℝ = 0 :=
    inner_H4_orth hN _ _ (Pw_mem_H4 _) (Qw_orth hN _)
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [Pw_add_Qw _ hvH] at hpy
  have hPn := norm_Pw_sq hN (toL2 (mu3 N) (WC N * XC N))
  rw [Fin.sum_univ_four] at hPn
  obtain ⟨hn, he0, hz⟩ := mom_WX hN
  have hv2 : ‖toL2 (mu3 N) (WC N * XC N)‖ ^ 2 ≤ 1 / N + 1 / N * (1 / N) := by
    rw [norm_toL2_sq]; exact hn
  have he0' : ⟪eL N 0, toL2 (mu3 N) (WC N * XC N)⟫_ℝ = 1 / N := by
    rw [inner_eL_toL2]
    have e : ∀ x : Col N, eFn N 0 x * (WC N * XC N) x = (Xf x + Yf x) * Xf x := fun x => by
      show 1 * ((Xf x + Yf x) * Xf x) = _; ring
    simp only [e]; exact he0
  have he2' : ⟪eL N 2, toL2 (mu3 N) (WC N * XC N)⟫_ℝ = Real.sqrt N * (1 / N * (1 / N)) := by
    rw [inner_eL_toL2]
    have e : ∀ x : Col N, eFn N 2 x * (WC N * XC N) x = Real.sqrt N * (Zf x * ((Xf x + Yf x) * Xf x)) := fun x => by
      show Real.sqrt N * Zf x * ((Xf x + Yf x) * Xf x) = _; ring
    simp only [e]; rw [integral_const_mul, hz]
  set a : ℝ := 1 / N with ha
  have hNa : (N : ℝ) * a = 1 := by rw [ha]; field_simp
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have he2sq : (Real.sqrt N * (a * a)) ^ 2 = a * a * a := by
    rw [mul_pow, hsN]
    calc (N : ℝ) * (a * a) ^ 2 = ((N : ℝ) * a) * (a * a * a) := by ring
      _ = a * a * a := by rw [hNa, one_mul]
  rw [he0', he2'] at hPn
  nlinarith [sq_nonneg ⟪eL N 1, toL2 (mu3 N) (WC N * XC N)⟫_ℝ, sq_nonneg ⟪eL N 3, toL2 (mu3 N) (WC N * XC N)⟫_ℝ]

theorem toL2_XC_sub (hN : 2 ≤ N) (c : ℝ) :
    toL2 (mu3 N) (XC N - c • 1) = (Real.sqrt N)⁻¹ • eL N 1 - c • eL N 0 := by
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < N by omega))).ne'
  have he1 : eL N 1 = Real.sqrt N • toL2 (mu3 N) (XC N) := by
    show toL2 (mu3 N) (eFn N 1) = _
    rw [show eFn N 1 = Real.sqrt N • XC N from rfl, map_smul]
  rw [he1, smul_smul, inv_mul_cancel₀ hsN, one_smul, map_sub, map_smul, eL0_eq_one, one]

theorem toL2_XC_sub_mem (hN : 2 ≤ N) (c : ℝ) : toL2 (mu3 N) (XC N - c • 1) ∈ H4 N := by
  rw [toL2_XC_sub hN]
  exact (H4 N).sub_mem ((H4 N).smul_mem _ (eL_mem_H4 1)) ((H4 N).smul_mem _ (eL_mem_H4 0))

theorem norm_toL2_XC_sub (hN : 2 ≤ N) (c : ℝ) : ‖toL2 (mu3 N) (XC N - c • 1)‖ = Real.sqrt (1 / N + c ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [← Real.sqrt_sq (norm_nonneg _), toL2_XC_sub hN, ← real_inner_self_eq_norm_sq]
  congr 1
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, eL_orthonormal hN]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg]
  rw [show (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = 1 / N by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N), one_div]]
  ring

/-- the main term: ‖Q_w((X - c)V e_0)‖ ≤ J‖Q_w(WX)‖ + ρ_2‖X - c‖ -/
theorem Qw_XV_e0 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (c : ℝ) :
    ‖Qw N (mop (mu3 N) (vJ N J * (XC N - c • 1)) (eL N 0))‖ ≤
      J * Real.sqrt (1 / N - 1 / N * (1 / N) * (1 / N)) + rho2 J * Real.sqrt (1 / N + c ^ 2) := by
  have h1 : mop (mu3 N) (vJ N J * (XC N - c • 1)) (eL N 0) = Vop N J (toL2 (mu3 N) (XC N - c • 1)) := by
    rw [eL0_eq_one, one, ← toL2_mul, mul_one, toL2_mul]; rfl
  have hW : mop (mu3 N) (WC N) (toL2 (mu3 N) (XC N - c • 1)) =
      toL2 (mu3 N) (WC N * XC N) - c • toL2 (mu3 N) (WC N) := by
    rw [← toL2_mul, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul]
  have hWH4 : toL2 (mu3 N) (WC N) ∈ H4 N := by
    rw [toL2_WC_eq hN]; exact (H4 N).smul_mem _ ((H4 N).add_mem (eL_mem_H4 1) (eL_mem_H4 3))
  rw [h1, Vop_decomp, map_add, map_add, map_smul, Qw_of_H4 hN _ (toL2_XC_sub_mem hN c), zero_add, hW, map_sub,
    map_smul, Qw_of_H4 hN _ hWH4, smul_zero, sub_zero]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg hJ]
    refine mul_le_mul_of_nonneg_left ?_ hJ
    have h2 := Qw_WX_sq hN
    exact Real.le_sqrt_of_sq_le h2
  · refine (norm_Qw_le hN _).trans ((norm_mop_apply_le _ _).trans ?_)
    rw [norm_toL2_XC_sub hN]
    exact mul_le_mul_of_nonneg_right (norm_R2C_le hJ) (Real.sqrt_nonneg _)

theorem norm_vJXc (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (c : ℝ) :
    ‖vJ N J * (XC N - c • 1)‖ ≤ Real.exp (2 * J) * (1 + |c|) := by
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le)
  · refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun x => ?_
    simp only [vJ, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 := abs_dot_le (x 0) (x 1)
    have h2 := abs_dot_le (x 1) (x 2)
    unfold Xf Yf
    nlinarith [abs_le.mp h1, abs_le.mp h2]
  · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    rw [Real.norm_eq_abs]
    show |Xf x - c * 1| ≤ 1 + |c|
    have h1 := abs_dot_le (x 0) (x 1)
    unfold Xf
    rw [mul_one]
    exact (abs_sub _ _).trans (by linarith)

/-- ‖Q_w((X - c)V K^{1/2}h)‖ for h ∈ H -/
theorem Qw_XVK (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (c : ℝ) (h : Lp ℝ 2 (mu3 N)) (hh : h ∈ Hinv N) :
    ‖Qw N (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J h))‖ ≤
      Real.sqrt (kap0 N J) * |⟪eL N 0, h⟫_ℝ| *
        (J * Real.sqrt (1 / N - 1 / N * (1 / N) * (1 / N)) + rho2 J * Real.sqrt (1 / N + c ^ 2)) +
      Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * ‖Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0‖ +
        Real.sqrt (kap2 N J) * ‖Qw N h‖) := by
  rw [Khalf_split hN hJ h hh]
  simp only [map_add, map_smul]
  have hV := norm_vJXc hN hJ.le c
  have hnorm : ∀ x : Lp ℝ 2 (mu3 N), ‖Qw N (mop (mu3 N) (vJ N J * (XC N - c • 1)) x)‖ ≤
      Real.exp (2 * J) * (1 + |c|) * ‖x‖ := fun x =>
    (norm_Qw_le hN _).trans ((norm_mop_apply_le _ _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _)))
  have b1 : ‖(Real.sqrt (kap0 N J) * ⟪eL N 0, h⟫_ℝ) • Qw N (mop (mu3 N) (vJ N J * (XC N - c • 1)) (eL N 0))‖ ≤
      Real.sqrt (kap0 N J) * |⟪eL N 0, h⟫_ℝ| *
        (J * Real.sqrt (1 / N - 1 / N * (1 / N) * (1 / N)) + rho2 J * Real.sqrt (1 / N + c ^ 2)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Qw_XV_e0 hN hJ.le c) (by positivity)
  have b2 : ‖Real.sqrt (kap1 N J) • Qw N (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0))‖ ≤
      Real.sqrt (kap1 N J) * (Real.exp (2 * J) * (1 + |c|) * ‖Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0‖) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hnorm _) (Real.sqrt_nonneg _)
  have b3 := (hnorm (Khalf N J (Qw N h))).trans (mul_le_mul_of_nonneg_left
    (norm_Khalf_level2 hN hJ hJ1 _ (Qw_mem hN h) (Qw_orth hN h)) (by positivity))
  refine norm_add₃_le.trans ?_
  linarith [b1, b2, b3]

/-- ũ for the vertical type a: K^{1/2}(X - c_e)V K^{1/2}h/u¹₁ with h = T^i b -/
theorem uTil_a_eq {J : ℝ} (i : ℕ) :
    uTil N J EType.a i = (⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ)⁻¹ •
      Khalf N J (mop (mu3 N) (vJ N J * (XC N - (⟪G2S4a.phi1 N J, TX N J ((Top N J ^ i) (bvec N J))⟫_ℝ /
        ⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ) • 1)) (Khalf N J ((Top N J ^ i) (bvec N J)))) := by
  have hL1 : L1 N J EType.a i = Top N J ((Top N J ^ i) (bvec N J)) := by
    show (Top N J ^ (i + 1)) (bvec N J) = _
    rw [pow_apply_succ]
  unfold uTil uT
  rw [hL1, show LE N J EType.a i = TX N J ((Top N J ^ i) (bvec N J)) from rfl]
  congr 1
  set h := (Top N J ^ i) (bvec N J)
  set c := ⟪G2S4a.phi1 N J, TX N J h⟫_ℝ / ⟪G2S4a.phi1 N J, Top N J h⟫_ℝ
  have key : mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J h) =
      mop (mu3 N) (vJ N J * XC N) (Khalf N J h) - c • mop (mu3 N) (vJ N J) (Khalf N J h) := by
    have e : vJ N J * (XC N - c • 1) = vJ N J * XC N + (-c) • vJ N J := by
      rw [mul_sub, mul_smul_comm, mul_one, neg_smul, ← sub_eq_add_neg]
    rw [e, mop_add_v, mop_smul_v, neg_smul, ← sub_eq_add_neg]
  rw [key, map_sub, map_smul]
  rfl

end G2S1W
