/-
G2S1.W3E3a (W3c;: generic tools for (E3) of Lemma A.4, ‖ũ‖ ≤ c_U J.
ũ ⊥ φ_1 and φ_1 is O(J²) from the e_0 direction, so (1 - δ)‖ũ‖ ≤ ‖P_1ũ‖ + ‖Q_wũ‖ with P_1 = P - e_0e_0ᵀ.
P_1 acts on ũ diagonally: by c_R(s_k) - c_e√κ_1 (horizontal types) and by √κ_1 after K^{1/2} (vertical types).
‖P_1Ve_0‖² = Nk_1²(2k_0² + k_1²) from the column moments (the cruder bound J√(2/N) + ρ_2 fails at N = 4).
-/
import G2S1.W3E2h

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- ũ ⊥ φ_1 -/
theorem uTil_orth {J : ℝ} (ty : EType) (i : ℕ) : ⟪G2S4a.phi1 N J, uTil N J ty i⟫_ℝ = 0 := by
  unfold uTil uT
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right]
  rcases eq_or_ne ⟪G2S4a.phi1 N J, L1 N J ty i⟫_ℝ 0 with h | h
  · rw [h, inv_zero, zero_mul]
  · rw [div_mul_cancel₀ _ h, sub_self, mul_zero]

theorem e0_perp (hN : 2 ≤ N) (k : Fin 4) (hk : k ≠ 0) : ⟪eL N 0, eL N k⟫_ℝ = 0 := by
  rw [eL_orthonormal hN, if_neg (Ne.symm hk)]

theorem P1_sub (x y : Lp ℝ 2 (mu3 N)) : Pw N (x - y) - ⟪eL N 0, x - y⟫_ℝ • eL N 0 =
    (Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0) - (Pw N y - ⟪eL N 0, y⟫_ℝ • eL N 0) := by
  rw [map_sub, inner_sub_right, sub_smul]; abel

theorem norm_P1_sq (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) :
    ‖Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0‖ ^ 2 = ⟪eL N 1, x⟫_ℝ ^ 2 + ⟪eL N 2, x⟫_ℝ ^ 2 + ⟪eL N 3, x⟫_ℝ ^ 2 := by
  rw [P1_eq hN, norm_sq_e123 hN]

/-- **(1 - δ)‖x‖ ≤ ‖P_1x‖ + ‖Q_wx‖ for x ⊥ φ**, φ within δ of the e_0 direction -/
theorem norm_le_orth (hN : 2 ≤ N) (φ x : Lp ℝ 2 (mu3 N)) (hφ : φ ∈ Hinv N) (hx : x ∈ Hinv N)
    (horth : ⟪φ, x⟫_ℝ = 0) (a δ : ℝ) (ha : 0 < a) (hφ0 : a ≤ |⟪eL N 0, φ⟫_ℝ|)
    (hr : ‖Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0‖ + ‖Qw N φ‖ ≤ δ * a) :
    (1 - δ) * ‖x‖ ≤ ‖Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0‖ + ‖Qw N x‖ := by
  have hdec : ⟪eL N 0, x⟫_ℝ • eL N 0 + (Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0) + Qw N x = x := by
    calc _ = Pw N x + Qw N x := by abel
      _ = x := Pw_add_Qw x hx
  obtain ⟨r, hrdef⟩ : ∃ r, r = (Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0) + Qw N φ := ⟨_, rfl⟩
  have hφdec : ⟪eL N 0, φ⟫_ℝ • eL N 0 + r = φ := by
    rw [hrdef]
    calc _ = Pw N φ + Qw N φ := by abel
      _ = φ := Pw_add_Qw φ hφ
  have hnx : ‖x‖ ≤ |⟪eL N 0, x⟫_ℝ| + ‖Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0‖ + ‖Qw N x‖ := by
    conv_lhs => rw [← hdec]
    refine norm_add₃_le.trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_eq_abs, (eL_orthonormal' hN).1 0, mul_one]
  have h0 : ⟪eL N 0, φ⟫_ℝ * ⟪eL N 0, x⟫_ℝ + ⟪r, x⟫_ℝ = ⟪φ, x⟫_ℝ := by
    conv_rhs => rw [← hφdec]
    rw [inner_add_left, real_inner_smul_left]
  rw [horth] at h0
  have hr' : |⟪r, x⟫_ℝ| ≤ δ * a * ‖x‖ := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hrdef]; exact (norm_add_le _ _).trans hr
  have hx0 : a * |⟪eL N 0, x⟫_ℝ| ≤ a * (δ * ‖x‖) := by
    have e : ⟪eL N 0, φ⟫_ℝ * ⟪eL N 0, x⟫_ℝ = -⟪r, x⟫_ℝ := by linarith
    have h1 : |⟪eL N 0, φ⟫_ℝ| * |⟪eL N 0, x⟫_ℝ| ≤ δ * a * ‖x‖ := by rw [← abs_mul, e, abs_neg]; exact hr'
    have h2 := mul_le_mul_of_nonneg_right hφ0 (abs_nonneg ⟪eL N 0, x⟫_ℝ)
    linarith
  have hx0' : |⟪eL N 0, x⟫_ℝ| ≤ δ * ‖x‖ := le_of_mul_le_mul_left hx0 ha
  linarith

/-- an operator diagonal on e_1, e_2, e_3 with entries bounded by A contracts P_1 by A -/
theorem P1_diag_le (hN : 2 ≤ N) (x z : Lp ℝ 2 (mu3 N)) (d : Fin 4 → ℝ) (A : ℝ)
    (hz : ∀ k : Fin 4, k ≠ 0 → ⟪eL N k, z⟫_ℝ = d k * ⟪eL N k, x⟫_ℝ) (hd : ∀ k : Fin 4, k ≠ 0 → |d k| ≤ A) :
    ‖Pw N z - ⟪eL N 0, z⟫_ℝ • eL N 0‖ ≤ A * ‖Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0‖ := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hd 1 (by decide))
  have t : ∀ k : Fin 4, k ≠ 0 → ⟪eL N k, z⟫_ℝ ^ 2 ≤ A ^ 2 * ⟪eL N k, x⟫_ℝ ^ 2 := fun k hk => by
    rw [hz k hk, mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd k hk) 2)
      (sq_nonneg _)
  have h2 : ‖Pw N z - ⟪eL N 0, z⟫_ℝ • eL N 0‖ ^ 2 ≤ (A * ‖Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0‖) ^ 2 := by
    rw [mul_pow, norm_P1_sq hN, norm_P1_sq hN]
    have t1 := t 1 (by decide)
    have t2 := t 2 (by decide)
    have t3 := t 3 (by decide)
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _)) two_ne_zero).mp h2

/-- the column moments of Ve_0 = e^{J(X+Y)} on e_1, e_2, e_3 -/
theorem inner_eL_V_e0 (hN : 2 ≤ N) (J : ℝ) :
    ⟪eL N 1, Vop N J (eL N 0)⟫_ℝ = Real.sqrt N * (momJ N 1 J * momJ N 0 J) ∧
    ⟪eL N 2, Vop N J (eL N 0)⟫_ℝ = Real.sqrt N * (momJ N 1 J * momJ N 1 J) ∧
    ⟪eL N 3, Vop N J (eL N 0)⟫_ℝ = Real.sqrt N * (momJ N 0 J * momJ N 1 J) := by
  have hV : Vop N J (eL N 0) = toL2 (mu3 N) (vJ N J) := by
    show mop (mu3 N) (vJ N J) (eL N 0) = _
    rw [eL0_eq_one, one, ← toL2_mul, mul_one]
  rw [hV, inner_eL_toL2, inner_eL_toL2, inner_eL_toL2]
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ x : Col N, eFn N 1 x * vJ N J x =
        Real.sqrt N * (Xf x ^ 1 * Yf x ^ 0 * Zf x ^ 0 * Real.exp (J * (Xf x + Yf x))) := fun x => by
      show Real.sqrt N * Xf x * Real.exp (J * (Xf x + Yf x)) = _; ring
    simp only [e]
    rw [integral_const_mul, col_mom hN J 1 0 0 (by norm_num)]
    rfl
  · have e : ∀ x : Col N, eFn N 2 x * vJ N J x =
        Real.sqrt N * (Xf x ^ 0 * Yf x ^ 0 * Zf x ^ 1 * Real.exp (J * (Xf x + Yf x))) := fun x => by
      show Real.sqrt N * Zf x * Real.exp (J * (Xf x + Yf x)) = _; ring
    simp only [e]
    rw [integral_const_mul, col_mom hN J 0 0 1 (by norm_num)]
    rfl
  · have e : ∀ x : Col N, eFn N 3 x * vJ N J x =
        Real.sqrt N * (Xf x ^ 0 * Yf x ^ 1 * Zf x ^ 0 * Real.exp (J * (Xf x + Yf x))) := fun x => by
      show Real.sqrt N * Yf x * Real.exp (J * (Xf x + Yf x)) = _; ring
    simp only [e]
    rw [integral_const_mul, col_mom hN J 0 1 0 (by norm_num)]
    rfl

/-- **‖P_1Ve_0‖² = Nk_1²(2k_0² + k_1²)** -/
theorem norm_P1_Ve0_sq (hN : 2 ≤ N) (J : ℝ) :
    ‖Pw N (Vop N J (eL N 0)) - ⟪eL N 0, Vop N J (eL N 0)⟫_ℝ • eL N 0‖ ^ 2 =
      N * (kConc N 1 J ^ 2 * (2 * kConc N 0 J ^ 2 + kConc N 1 J ^ 2)) := by
  obtain ⟨h1, h2, h3⟩ := inner_eL_V_e0 hN J
  have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [norm_P1_sq hN, h1, h2, h3, momJ_zero_eq hN, momJ_one_eq hN]
  linear_combination (kConc N 1 J ^ 2 * (2 * kConc N 0 J ^ 2 + kConc N 1 J ^ 2)) * hs

/-- the three coordinates of h = u'(φ + ε) -/
theorem split_facts (hN : 2 ≤ N) (u' : ℝ) (φ ε : Lp ℝ 2 (mu3 N)) (hφ1 : ‖φ‖ = 1) (P X E : ℝ)
    (hP : ‖Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0‖ ≤ P) (hX : ‖Qw N φ‖ ≤ X) (hE : ‖ε‖ ≤ E) :
    |⟪eL N 0, u' • (φ + ε)⟫_ℝ| ≤ |u'| * (1 + E) ∧
    ‖Pw N (u' • (φ + ε)) - ⟪eL N 0, u' • (φ + ε)⟫_ℝ • eL N 0‖ ≤ |u'| * (P + E) ∧
    ‖Qw N (u' • (φ + ε))‖ ≤ |u'| * (X + E) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [real_inner_smul_right, inner_add_right, abs_mul]
    have a1 := abs_e0_le hN φ
    have a2 := abs_e0_le hN ε
    rw [hφ1] at a1
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  · rw [P1_smul, P1_add, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hP ((norm_P1_le hN ε).trans hE)))
      (abs_nonneg _)
  · rw [map_smul, map_add, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hX ((norm_Qw_le hN ε).trans hE)))
      (abs_nonneg _)

/-- ‖P_1VK^{1/2}h‖ on H by levels -/
theorem P1_V_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (B0 : ℝ)
    (hB0 : ‖Pw N (Vop N J (eL N 0)) - ⟪eL N 0, Vop N J (eL N 0)⟫_ℝ • eL N 0‖ ≤ B0)
    (h : Lp ℝ 2 (mu3 N)) (hh : h ∈ Hinv N) :
    ‖Pw N (Vop N J (Khalf N J h)) - ⟪eL N 0, Vop N J (Khalf N J h)⟫_ℝ • eL N 0‖ ≤
      Real.sqrt (kap0 N J) * |⟪eL N 0, h⟫_ℝ| * B0 +
      Real.exp (2 * J) * (Real.sqrt (kap1 N J) * ‖Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0‖ +
        Real.sqrt (kap2 N J) * ‖Qw N h‖) := by
  rw [Khalf_split hN hJ h hh, map_add (Vop N J), map_add (Vop N J), map_smul (Vop N J), map_smul (Vop N J), P1_add,
    P1_add, P1_smul, P1_smul]
  have hV : ∀ z, ‖Vop N J z‖ ≤ Real.exp (2 * J) * ‖z‖ := fun z =>
    ((Vop N J).le_opNorm z).trans (mul_le_mul_of_nonneg_right (norm_Vop_le hJ.le) (norm_nonneg _))
  have b1 : ‖(Real.sqrt (kap0 N J) * ⟪eL N 0, h⟫_ℝ) •
      (Pw N (Vop N J (eL N 0)) - ⟪eL N 0, Vop N J (eL N 0)⟫_ℝ • eL N 0)‖ ≤
      Real.sqrt (kap0 N J) * |⟪eL N 0, h⟫_ℝ| * B0 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hB0 (by positivity)
  have b2 : ‖Real.sqrt (kap1 N J) • (Pw N (Vop N J (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0)) -
      ⟪eL N 0, Vop N J (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0)⟫_ℝ • eL N 0)‖ ≤
      Real.sqrt (kap1 N J) * (Real.exp (2 * J) * ‖Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0‖) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_P1_le hN _).trans (hV _)) (Real.sqrt_nonneg _)
  have b3 : ‖Pw N (Vop N J (Khalf N J (Qw N h))) - ⟪eL N 0, Vop N J (Khalf N J (Qw N h))⟫_ℝ • eL N 0‖ ≤
      Real.exp (2 * J) * (Real.sqrt (kap2 N J) * ‖Qw N h‖) :=
    (norm_P1_le hN _).trans ((hV _).trans (mul_le_mul_of_nonneg_left
      (norm_Khalf_level2 hN hJ hJ1 _ (Qw_mem hN h) (Qw_orth hN h)) (Real.exp_pos _).le))
  refine norm_add₃_le.trans ?_
  linarith [b1, b2, b3]

/-- **the horizontal (E3) core**: ‖P_1ũ‖ ≤ (M + |c_e|√κ_1)‖P_1y‖/|u¹₁|, |c_e| ≤ R_φY_b -/
theorem e3_hor_core (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (τ : Fin 3) (i : ℕ)
    (hL1 : L1 N J ty i = Khalf N J (chainVec N J i)) (hLE : LE N J ty i = RKhalf N J τ (chainVec N J i))
    (M Rφ Yb Pb S1 : ℝ) (hM : ∀ k : Fin 4, k ≠ 0 → |cR N J τ (sIdx k)| ≤ M)
    (hRφ : ‖RKhalf N J τ (G2S4a.phi1 N J)‖ ≤ Rφ)
    (hu : 0 < |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ|)
    (hY : ‖chainVec N J i‖ ≤ Yb * |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ|)
    (hYP : ‖Pw N (chainVec N J i) - ⟪eL N 0, chainVec N J i⟫_ℝ • eL N 0‖ ≤
      Pb * |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ|)
    (hs1 : Real.sqrt (kap1 N J) ≤ S1) :
    ‖Pw N (uTil N J ty i) - ⟪eL N 0, uTil N J ty i⟫_ℝ • eL N 0‖ ≤ (M + Rφ * Yb * S1) * Pb := by
  set y := chainVec N J i with hy
  set φ := G2S4a.phi1 N J with hφ
  set u := ⟪φ, Khalf N J y⟫_ℝ with hudef
  set c := ⟪φ, RKhalf N J τ y⟫_ℝ / u with hcdef
  rw [uTil_hor_eq ty τ i hL1 hLE]
  have hce : |c| ≤ Rφ * Yb := by
    rw [hcdef, abs_div, div_le_iff₀ hu, ← sa_inner _ (RKhalf_isSelfAdjoint hN hJ τ)]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hRφ0 : 0 ≤ Rφ := le_trans (norm_nonneg _) hRφ
    calc ‖RKhalf N J τ φ‖ * ‖y‖ ≤ Rφ * (Yb * |u|) := mul_le_mul hRφ hY (norm_nonneg _) hRφ0
      _ = Rφ * Yb * |u| := by ring
  have hRY : 0 ≤ Rφ * Yb := (abs_nonneg _).trans hce
  have hS1 : 0 ≤ S1 := (Real.sqrt_nonneg _).trans hs1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 (by decide))
  have hdiag := P1_diag_le hN y (u⁻¹ • (RKhalf N J τ y - c • Khalf N J y))
    (fun k => u⁻¹ * (cR N J τ (sIdx k) - c * Real.sqrt (kap1 N J))) (|u|⁻¹ * (M + Rφ * Yb * S1))
    (fun k hk => by
      beta_reduce
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        ← sa_inner _ (RKhalf_isSelfAdjoint hN hJ τ), RKhalf_eL hN hJ τ k, real_inner_smul_left,
        ← sa_inner _ (Khalf_isSelfAdjoint hN hJ), Khalf_level1 hN hJ (eL N k) (eL_mem_H4 k) (e0_perp hN k hk),
        real_inner_smul_left]
      ring)
    (fun k hk => by
      rw [abs_mul, abs_inv]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
      refine (abs_sub _ _).trans (add_le_add (hM k hk) ?_)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul hce hs1 (Real.sqrt_nonneg _) hRY)
  refine hdiag.trans ?_
  calc |u|⁻¹ * (M + Rφ * Yb * S1) * ‖Pw N y - ⟪eL N 0, y⟫_ℝ • eL N 0‖
      ≤ |u|⁻¹ * (M + Rφ * Yb * S1) * (Pb * |u|) :=
        mul_le_mul_of_nonneg_left hYP (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
          (add_nonneg hM0 (mul_nonneg hRY hS1)))
    _ = (M + Rφ * Yb * S1) * Pb * (|u|⁻¹ * |u|) := by ring
    _ = (M + Rφ * Yb * S1) * Pb := by rw [inv_mul_cancel₀ hu.ne', mul_one]

/-- ‖y‖ and ‖P_1y‖ against |u¹₁| for the chain vector y (the cases i = 0 and i ≥ 1 merged by max) -/
theorem hor_chain_facts (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (i : ℕ) (a E P X B0 : ℝ)
    (hk21 : kap2 N J ≤ kap1 N J) (hk10 : kap1 N J ≤ kap0 N J) (hlam1 : 1 ≤ dLam (S0op N J) 0)
    (hφ1 : ‖G2S4a.phi1 N J‖ = 1) (ha : 0 < a) (hb : a ≤ |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ|)
    (hE : ∀ m, ‖epsL N J EType.t m‖ ≤ E)
    (hP : ‖Pw N (G2S4a.phi1 N J) - ⟪eL N 0, G2S4a.phi1 N J⟫_ℝ • eL N 0‖ ≤ P) (hX : ‖Qw N (G2S4a.phi1 N J)‖ ≤ X)
    (hB0 : ‖Pw N (Vop N J (eL N 0)) - ⟪eL N 0, Vop N J (eL N 0)⟫_ℝ • eL N 0‖ ≤ B0) :
    0 < |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ| ∧
    ‖chainVec N J i‖ ≤ max (Real.exp (2 * J) / a) (Real.exp (2 * J) * (Real.sqrt (kap0 N J) * (1 + E))) *
      |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ| ∧
    ‖Pw N (chainVec N J i) - ⟪eL N 0, chainVec N J i⟫_ℝ • eL N 0‖ ≤
      max (B0 / a) (Real.sqrt (kap0 N J) * (1 + E) * B0 +
        Real.exp (2 * J) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E))) *
      |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ| := by
  obtain ⟨Ym, hYm⟩ : ∃ Ym, Ym = max (Real.exp (2 * J) / a) (Real.exp (2 * J) * (Real.sqrt (kap0 N J) * (1 + E))) :=
    ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm, Pm = max (B0 / a) (Real.sqrt (kap0 N J) * (1 + E) * B0 +
      Real.exp (2 * J) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E))) := ⟨_, rfl⟩
  rw [← hYm, ← hPm]
  have hY1 : Real.exp (2 * J) / a ≤ Ym := by rw [hYm]; exact le_max_left _ _
  have hY2 : Real.exp (2 * J) * (Real.sqrt (kap0 N J) * (1 + E)) ≤ Ym := by rw [hYm]; exact le_max_right _ _
  have hP1' : B0 / a ≤ Pm := by rw [hPm]; exact le_max_left _ _
  have hP2 : Real.sqrt (kap0 N J) * (1 + E) * B0 +
      Real.exp (2 * J) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E)) ≤ Pm := by
    rw [hPm]; exact le_max_right _ _
  have hB00 : 0 ≤ B0 := (norm_nonneg _).trans hB0
  have hY0 : 0 ≤ Ym := (div_nonneg (Real.exp_pos _).le ha.le).trans hY1
  have hP0 : 0 ≤ Pm := (div_nonneg hB00 ha.le).trans hP1'
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hKy : Khalf N J (chainVec N J 0) = bvec N J := rfl
    have hy : chainVec N J 0 = Vop N J (eL N 0) := rfl
    rw [hKy, hy]
    have hu : 0 < |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ| := lt_of_lt_of_le ha hb
    refine ⟨hu, ?_, ?_⟩
    · have h1 : ‖Vop N J (eL N 0)‖ ≤ Real.exp (2 * J) := by
        refine ((Vop N J).le_opNorm _).trans ?_
        rw [(eL_orthonormal' hN).1 0, mul_one]; exact norm_Vop_le hJ.le
      calc ‖Vop N J (eL N 0)‖ ≤ Real.exp (2 * J) / a * a := by rw [div_mul_cancel₀ _ ha.ne']; exact h1
        _ ≤ Ym * |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ| := mul_le_mul hY1 hb ha.le hY0
    · calc _ ≤ B0 / a * a := by rw [div_mul_cancel₀ _ ha.ne']; exact hB0
        _ ≤ Pm * |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ| := mul_le_mul hP1' hb ha.le hP0
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hbne : ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ ≠ 0 := abs_pos.mp (lt_of_lt_of_le ha hb)
    have hsplit := Tpow_b_split hN hJ m hbne
    set u' := dLam (S0op N J) 0 ^ m * ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ with hu'
    have hl1 := lam1_pos hN hJ
    have hKy : Khalf N J (chainVec N J (m + 1)) = (Top N J ^ (m + 1)) (bvec N J) := Khalf_chainVec hN hJ (m + 1)
    have hu1 : ⟪G2S4a.phi1 N J, Khalf N J (chainVec N J (m + 1))⟫_ℝ = dLam (S0op N J) 0 * u' := by
      rw [hKy, hu']
      have := u1_eq hN hJ EType.t (m + 1)
      rw [show u1 N J EType.t (m + 1) = ⟪G2S4a.phi1 N J, (Top N J ^ (m + 1)) (bvec N J)⟫_ℝ from rfl] at this
      rw [this]; show dLam (S0op N J) 0 ^ (m + 1) * _ = _; ring
    have hu'0 : 0 < |u'| := by
      rw [hu', abs_mul, abs_pow, abs_of_pos hl1]; exact mul_pos (pow_pos hl1 _) (lt_of_lt_of_le ha hb)
    have huabs : |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J (m + 1))⟫_ℝ| = dLam (S0op N J) 0 * |u'| := by
      rw [hu1, abs_mul, abs_of_pos hl1]
    have hlamu : |u'| ≤ dLam (S0op N J) 0 * |u'| := le_mul_of_one_le_left (abs_nonneg _) hlam1
    have hyeq : chainVec N J (m + 1) = Vop N J (Khalf N J (u' • (G2S4a.phi1 N J + epsL N J EType.t m))) := by
      rw [chainVec_succ' hN hJ m, hsplit]
    have hφH := dPhi_mem hN hJ 0
    have hεH : epsL N J EType.t m ∈ Hinv N := by
      have h := (Hinv N).sub_mem (Top_pow_mem hN hJ m _ (bvec_mem hN hJ)) ((Hinv N).smul_mem u' hφH)
      have e : epsL N J EType.t m = u'⁻¹ • ((Top N J ^ m) (bvec N J) - u' • G2S4a.phi1 N J) := by
        rw [hsplit, smul_add, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (abs_pos.mp hu'0), one_smul]
      rw [e]; exact (Hinv N).smul_mem _ h
    have hhH : u' • (G2S4a.phi1 N J + epsL N J EType.t m) ∈ Hinv N :=
      (Hinv N).smul_mem _ ((Hinv N).add_mem hφH hεH)
    obtain ⟨s0b, s1b, s2b⟩ := split_facts hN u' _ _ hφ1 P X E hP hX (hE m)
    rw [huabs]
    refine ⟨mul_pos hl1 hu'0, ?_, ?_⟩
    · rw [hyeq]
      have h1 := ((Vop N J).le_opNorm (Khalf N J (u' • (G2S4a.phi1 N J + epsL N J EType.t m)))).trans
        (mul_le_mul_of_nonneg_right (norm_Vop_le hJ.le) (norm_nonneg _))
      have h2 := Khalf_norm_le0 hN hJ hJ1 hk21 hk10 _ hhH
      have hn : ‖u' • (G2S4a.phi1 N J + epsL N J EType.t m)‖ ≤ |u'| * (1 + E) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [hφ1]; linarith [hE m])) (abs_nonneg _)
      calc _ ≤ Real.exp (2 * J) * ‖Khalf N J (u' • (G2S4a.phi1 N J + epsL N J EType.t m))‖ := h1
        _ ≤ Real.exp (2 * J) * (Real.sqrt (kap0 N J) * (|u'| * (1 + E))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)))
            (Real.exp_pos _).le
        _ = Real.exp (2 * J) * (Real.sqrt (kap0 N J) * (1 + E)) * |u'| := by ring
        _ ≤ Ym * |u'| := mul_le_mul_of_nonneg_right hY2 (abs_nonneg _)
        _ ≤ Ym * (dLam (S0op N J) 0 * |u'|) := mul_le_mul_of_nonneg_left hlamu hY0
    · rw [hyeq]
      have h := P1_V_Khalf hN hJ hJ1 B0 hB0 _ hhH
      have t1 : Real.sqrt (kap0 N J) * |⟪eL N 0, u' • (G2S4a.phi1 N J + epsL N J EType.t m)⟫_ℝ| * B0 ≤
          Real.sqrt (kap0 N J) * (|u'| * (1 + E)) * B0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s0b (Real.sqrt_nonneg _)) hB00
      have t2 : Real.exp (2 * J) * (Real.sqrt (kap1 N J) *
          ‖Pw N (u' • (G2S4a.phi1 N J + epsL N J EType.t m)) -
            ⟪eL N 0, u' • (G2S4a.phi1 N J + epsL N J EType.t m)⟫_ℝ • eL N 0‖ +
          Real.sqrt (kap2 N J) * ‖Qw N (u' • (G2S4a.phi1 N J + epsL N J EType.t m))‖) ≤
          Real.exp (2 * J) * (Real.sqrt (kap1 N J) * (|u'| * (P + E)) + Real.sqrt (kap2 N J) * (|u'| * (X + E))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left s1b (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left s2b (Real.sqrt_nonneg _))) (Real.exp_pos _).le
      have e : Real.sqrt (kap0 N J) * (|u'| * (1 + E)) * B0 +
          Real.exp (2 * J) * (Real.sqrt (kap1 N J) * (|u'| * (P + E)) + Real.sqrt (kap2 N J) * (|u'| * (X + E))) =
          (Real.sqrt (kap0 N J) * (1 + E) * B0 +
            Real.exp (2 * J) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E))) * |u'| := by ring
      have h3 := mul_le_mul_of_nonneg_right hP2 (abs_nonneg u')
      have h4 := mul_le_mul_of_nonneg_left hlamu hP0
      linarith [h, t1, t2, e, h3, h4]

/-- the vertical setup: h = T^i b = u'(φ_1 + ε), |u'| ≤ |u¹₁|, ‖TXh‖ ≤ κ_0e^{2J}|u'|(1 + E) -/
theorem vert_setup (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (i : ℕ) (E : ℝ)
    (hk21 : kap2 N J ≤ kap1 N J) (hk10 : kap1 N J ≤ kap0 N J) (hlam1 : 1 ≤ dLam (S0op N J) 0)
    (hφ1 : ‖G2S4a.phi1 N J‖ = 1) (hb : 0 < |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ|) (hE : ‖epsL N J EType.t i‖ ≤ E) :
    ∃ u' : ℝ, (Top N J ^ i) (bvec N J) = u' • (G2S4a.phi1 N J + epsL N J EType.t i) ∧
      epsL N J EType.t i ∈ Hinv N ∧ 0 < |u'| ∧
      |u'| ≤ |⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ| ∧
      ‖TX N J ((Top N J ^ i) (bvec N J))‖ ≤
        Real.sqrt (kap0 N J) * (Real.exp (2 * J) * (Real.sqrt (kap0 N J) * (|u'| * (1 + E)))) := by
  have hbne : ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ ≠ 0 := abs_pos.mp hb
  have hsplit := Tpow_b_split hN hJ i hbne
  have hl1 := lam1_pos hN hJ
  have hu1 : ⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ =
      dLam (S0op N J) 0 * (dLam (S0op N J) 0 ^ i * ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ) := by
    have h := u1_eq hN hJ EType.t (i + 1)
    rw [show u1 N J EType.t (i + 1) = ⟪G2S4a.phi1 N J, (Top N J ^ (i + 1)) (bvec N J)⟫_ℝ from rfl,
      pow_apply_succ] at h
    rw [h]; show dLam (S0op N J) 0 ^ (i + 1) * _ = _; ring
  obtain ⟨u', hu'⟩ : ∃ u', u' = dLam (S0op N J) 0 ^ i * ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ := ⟨_, rfl⟩
  rw [← hu'] at hsplit hu1
  have hu'0 : 0 < |u'| := by
    rw [hu', abs_mul, abs_pow, abs_of_pos hl1]; exact mul_pos (pow_pos hl1 _) hb
  have hφH := dPhi_mem hN hJ 0
  refine ⟨u', hsplit, ?_, hu'0, ?_, ?_⟩
  · have h := (Hinv N).sub_mem (Top_pow_mem hN hJ i _ (bvec_mem hN hJ)) ((Hinv N).smul_mem u' hφH)
    have e : epsL N J EType.t i = u'⁻¹ • ((Top N J ^ i) (bvec N J) - u' • G2S4a.phi1 N J) := by
      rw [hsplit, smul_add, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (abs_pos.mp hu'0), one_smul]
    rw [e]; exact (Hinv N).smul_mem _ h
  · rw [hu1, abs_mul, abs_of_pos hl1]; exact le_mul_of_one_le_left (abs_nonneg _) hlam1
  · have hhn : ‖(Top N J ^ i) (bvec N J)‖ ≤ |u'| * (1 + E) := by
      rw [hsplit, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [hφ1]; linarith)) (abs_nonneg _)
    exact (norm_TX_le hN hJ hJ1 hk21 hk10 _ (Top_pow_mem hN hJ i _ (bvec_mem hN hJ))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhn (Real.sqrt_nonneg _))
        (Real.exp_pos _).le) (Real.sqrt_nonneg _))

/-- **the vertical (E3) core**: ‖P_1ũ‖ for ũ = u⁻¹K^{1/2}(X - c)VK^{1/2}(u'(φ + ε)), |u'| ≤ |u| -/
theorem e3_ver_core (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (u u' c : ℝ) (φ ε : Lp ℝ 2 (mu3 N))
    (hφH : φ ∈ Hinv N) (hεH : ε ∈ Hinv N) (hφ1 : ‖φ‖ = 1) (P X E B0 : ℝ)
    (hP : ‖Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0‖ ≤ P) (hX : ‖Qw N φ‖ ≤ X) (hE : ‖ε‖ ≤ E)
    (hB0 : ‖Pw N (Vop N J (eL N 0)) - ⟪eL N 0, Vop N J (eL N 0)⟫_ℝ • eL N 0‖ ≤ B0)
    (hu : |u'| ≤ |u|) (hu0 : 0 < |u|) :
    ‖Pw N (u⁻¹ • Khalf N J (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J (u' • (φ + ε))))) -
      ⟪eL N 0, u⁻¹ • Khalf N J (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J (u' • (φ + ε))))⟫_ℝ • eL N 0‖ ≤
      Real.sqrt (kap1 N J) * (Real.sqrt (kap0 N J) * (1 + E) * ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E))) := by
  obtain ⟨s0b, s1b, s2b⟩ := split_facts hN u' φ ε hφ1 P X E hP hX hE
  have hH : u' • (φ + ε) ∈ Hinv N := (Hinv N).smul_mem _ ((Hinv N).add_mem hφH hεH)
  obtain ⟨h, hhdef⟩ : ∃ h, h = u' • (φ + ε) := ⟨_, rfl⟩
  rw [← hhdef] at hH s0b s1b s2b ⊢
  obtain ⟨w, hwdef⟩ : ∃ w, w = mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J h) := ⟨_, rfl⟩
  rw [← hwdef]
  have hstep1 : ‖Pw N (u⁻¹ • Khalf N J w) - ⟪eL N 0, u⁻¹ • Khalf N J w⟫_ℝ • eL N 0‖ ≤
      (|u|⁻¹ * Real.sqrt (kap1 N J)) * ‖Pw N w - ⟪eL N 0, w⟫_ℝ • eL N 0‖ := by
    refine P1_diag_le hN w _ (fun _ => u⁻¹ * Real.sqrt (kap1 N J)) _ (fun k hk => ?_) (fun k _ => ?_)
    · beta_reduce
      rw [real_inner_smul_right, ← sa_inner _ (Khalf_isSelfAdjoint hN hJ),
        Khalf_level1 hN hJ (eL N k) (eL_mem_H4 k) (e0_perp hN k hk), real_inner_smul_left]
      ring
    · exact le_of_eq (by rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)])
  have hg0 : mop (mu3 N) (vJ N J * (XC N - c • 1)) (eL N 0) =
      (Real.sqrt N)⁻¹ • Vop N J (eL N 1) - c • Vop N J (eL N 0) := by
    have h1 : mop (mu3 N) (vJ N J * (XC N - c • 1)) (eL N 0) = Vop N J (toL2 (mu3 N) (XC N - c • 1)) := by
      rw [eL0_eq_one, one, ← toL2_mul, mul_one, toL2_mul]; rfl
    rw [h1, toL2_XC_sub hN, map_sub, map_smul, map_smul]
  have hw : w = (Real.sqrt (kap0 N J) * ⟪eL N 0, h⟫_ℝ) •
      ((Real.sqrt N)⁻¹ • Vop N J (eL N 1) - c • Vop N J (eL N 0)) +
      mop (mu3 N) (vJ N J * (XC N - c • 1))
        (Real.sqrt (kap1 N J) • (Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0) + Khalf N J (Qw N h)) := by
    rw [hwdef, Khalf_split hN hJ h hH, add_assoc, map_add, map_smul, hg0]
  have hB00 : 0 ≤ B0 := (norm_nonneg _).trans hB0
  have hP1w : ‖Pw N w - ⟪eL N 0, w⟫_ℝ • eL N 0‖ ≤ Real.sqrt (kap0 N J) * |⟪eL N 0, h⟫_ℝ| *
      ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) +
      Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * ‖Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0‖ +
        Real.sqrt (kap2 N J) * ‖Qw N h‖) := by
    rw [hw, P1_add, P1_smul, P1_sub, P1_smul, P1_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _)))
        (mul_le_mul_of_nonneg_left hB0 (abs_nonneg _))
      refine (norm_P1_le hN _).trans (((Vop N J).le_opNorm _).trans ?_)
      rw [(eL_orthonormal' hN).1 1, mul_one]; exact norm_Vop_le hJ.le
    · refine (norm_P1_le hN _).trans ((norm_mop_apply_le _ _).trans ?_)
      refine mul_le_mul (norm_vJXc hN hJ.le c) ?_ (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      · exact norm_Khalf_level2 hN hJ hJ1 _ (Qw_mem hN h) (Qw_orth hN h)
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have hP0 : 0 ≤ P := (norm_nonneg _).trans hP
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
  have s0 := Real.sqrt_nonneg (kap0 N J)
  have s1 := Real.sqrt_nonneg (kap1 N J)
  have s2 := Real.sqrt_nonneg (kap2 N J)
  have hec : 0 ≤ Real.exp (2 * J) * (1 + |c|) := by positivity
  have hA0 : 0 ≤ (Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0 :=
    add_nonneg (by positivity) (mul_nonneg (abs_nonneg _) hB00)
  have t1 : Real.sqrt (kap0 N J) * |⟪eL N 0, h⟫_ℝ| * ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) ≤
      Real.sqrt (kap0 N J) * (|u'| * (1 + E)) * ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s0b s0) hA0
  have t2 : Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * ‖Pw N h - ⟪eL N 0, h⟫_ℝ • eL N 0‖ +
      Real.sqrt (kap2 N J) * ‖Qw N h‖) ≤ Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (|u'| * (P + E)) +
      Real.sqrt (kap2 N J) * (|u'| * (X + E))) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left s1b s1) (mul_le_mul_of_nonneg_left s2b s2)) hec
  have hB0' : 0 ≤ Real.sqrt (kap0 N J) * (1 + E) * ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) +
      Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E)) := by
    have a1 : 0 ≤ Real.sqrt (kap0 N J) * (1 + E) * ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) :=
      mul_nonneg (mul_nonneg s0 (by linarith)) hA0
    have a2 : 0 ≤ Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E)) :=
      mul_nonneg hec (add_nonneg (mul_nonneg s1 (by linarith)) (mul_nonneg s2 (by linarith)))
    linarith
  have hw' : ‖Pw N w - ⟪eL N 0, w⟫_ℝ • eL N 0‖ ≤ |u'| * (Real.sqrt (kap0 N J) * (1 + E) *
      ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) +
      Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E))) := by
    have e : Real.sqrt (kap0 N J) * (|u'| * (1 + E)) * ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (|u'| * (P + E)) +
          Real.sqrt (kap2 N J) * (|u'| * (X + E))) =
        |u'| * (Real.sqrt (kap0 N J) * (1 + E) * ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) +
          Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E))) := by
      ring
    linarith [hP1w, t1, t2, e]
  have hratio : |u|⁻¹ * |u'| ≤ 1 := by rw [← div_eq_inv_mul, div_le_one hu0]; exact hu
  refine hstep1.trans ?_
  calc |u|⁻¹ * Real.sqrt (kap1 N J) * ‖Pw N w - ⟪eL N 0, w⟫_ℝ • eL N 0‖
      ≤ |u|⁻¹ * Real.sqrt (kap1 N J) * (|u'| * (Real.sqrt (kap0 N J) * (1 + E) *
        ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E)))) :=
        mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = (|u|⁻¹ * |u'|) * (Real.sqrt (kap1 N J) * (Real.sqrt (kap0 N J) * (1 + E) *
        ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E)))) := by
        ring
    _ ≤ 1 * (Real.sqrt (kap1 N J) * (Real.sqrt (kap0 N J) * (1 + E) *
        ((Real.sqrt N)⁻¹ * Real.exp (2 * J) + |c| * B0) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E)))) :=
        mul_le_mul_of_nonneg_right hratio (mul_nonneg s1 hB0')
    _ = _ := one_mul _

end G2S1W
