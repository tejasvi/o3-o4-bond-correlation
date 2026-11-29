/-
G2S1.W3E2d (W3c;: (E2) for the horizontal edge types t, h, bb, at N = 3 and N = 4.
Q_wũ = (R_τK^{1/2} - c_e K^{1/2})Q_w y/u¹₁; the level-≥2 coefficients of R_τK^{1/2} are ≤ (5/29)J (N = 3) and 0.11J (N = 4)
(W3E2b); |c_e| ≤ ‖R_τK^{1/2}φ_1‖‖y‖/|u¹₁| = O(J); ‖Q_w y‖/|u¹₁| ≤ ρ_2/0.9999 at the end and ≤ (ρ_2 + O(J⁴))/λ_1 beyond (§A.5).
-/
import G2S1.W3E2c

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem norm_P1_le (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : ‖Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0‖ ≤ ‖x‖ := by
  have h := norm_perp_e0_le hN (Pw N x)
  rw [inner_eL_Pw hN] at h
  exact h.trans (norm_Pw_le hN x)

theorem P1_add (x y : Lp ℝ 2 (mu3 N)) : Pw N (x + y) - ⟪eL N 0, x + y⟫_ℝ • eL N 0 =
    (Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0) + (Pw N y - ⟪eL N 0, y⟫_ℝ • eL N 0) := by
  rw [map_add, inner_add_right, add_smul]; abel

theorem P1_smul (c : ℝ) (x : Lp ℝ 2 (mu3 N)) : Pw N (c • x) - ⟪eL N 0, c • x⟫_ℝ • eL N 0 =
    c • (Pw N x - ⟪eL N 0, x⟫_ℝ • eL N 0) := by
  rw [map_smul, real_inner_smul_right, smul_sub, smul_smul]

theorem abs_e0_le (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : |⟪eL N 0, x⟫_ℝ| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm (eL N 0) x
  rwa [(eL_orthonormal' hN).1 0, one_mul] at h

/-- the three-term bound for h = u(φ + ε) -/
theorem Qw_V_Khalf_split (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (u : ℝ) (φ ε : Lp ℝ 2 (mu3 N))
    (hφH : φ ∈ Hinv N) (hεH : ε ∈ Hinv N) (hφ1 : ‖φ‖ = 1) (P X E : ℝ)
    (hP : ‖Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0‖ ≤ P) (hX : ‖Qw N φ‖ ≤ X) (hE : ‖ε‖ ≤ E) :
    ‖Qw N (Vop N J (Khalf N J (u • (φ + ε))))‖ ≤ |u| * (Real.sqrt (kap0 N J) * (1 + E) * rho2 J +
      Real.sqrt (kap1 N J) * ((2 * J + rho2 J) * (P + E)) +
      Real.exp (2 * J) * (Real.sqrt (kap2 N J) * (X + E))) := by
  have hH : u • (φ + ε) ∈ Hinv N := (Hinv N).smul_mem _ ((Hinv N).add_mem hφH hεH)
  have h := Qw_V_Khalf hN hJ hJ1 _ hH
  have h0 : |⟪eL N 0, u • (φ + ε)⟫_ℝ| ≤ |u| * (1 + E) := by
    rw [real_inner_smul_right, inner_add_right, abs_mul]
    have a1 := abs_e0_le hN φ
    have a2 := abs_e0_le hN ε
    rw [hφ1] at a1
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have h1 : ‖Pw N (u • (φ + ε)) - ⟪eL N 0, u • (φ + ε)⟫_ℝ • eL N 0‖ ≤ |u| * (P + E) := by
    rw [P1_smul, P1_add, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hP ((norm_P1_le hN ε).trans hE)))
      (abs_nonneg _)
  have h2 : ‖Qw N (u • (φ + ε))‖ ≤ |u| * (X + E) := by
    rw [map_smul, map_add, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hX ((norm_Qw_le hN ε).trans hE)))
      (abs_nonneg _)
  have s0 := Real.sqrt_nonneg (kap0 N J)
  have s1 := Real.sqrt_nonneg (kap1 N J)
  have s2 := Real.sqrt_nonneg (kap2 N J)
  have hρ := rho2_nonneg hJ.le
  have he := (Real.exp_pos (2 * J)).le
  refine h.trans ?_
  have t1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 s0) hρ
  have t2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * J + rho2 J)) s1
  have t3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 s2) he
  nlinarith [t1, t2, t3]

/-- **the core of the horizontal (E2)** -/
theorem e2_hor_core (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (τ : Fin 3) (i : ℕ)
    (hL1 : L1 N J ty i = Khalf N J (chainVec N J i)) (hLE : LE N J ty i = RKhalf N J τ (chainVec N J i))
    (C : ℝ) (hC0 : 0 ≤ C) (hcoef : ∀ s : Fin 3 → ℕ, 4 ≤ s 0 + s 1 + s 2 → |cR N J τ s| ≤ C)
    (hJ1 : J ≤ 1) (Rφ Yb Qb s2 : ℝ) (hRφ : ‖RKhalf N J τ (G2S4a.phi1 N J)‖ ≤ Rφ)
    (hu : 0 < |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ|)
    (hY : ‖chainVec N J i‖ ≤ Yb * |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ|)
    (hQ : ‖Qw N (chainVec N J i)‖ ≤ Qb * |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ|)
    (hs2 : Real.sqrt (kap2 N J) ≤ s2) (hQb : 0 ≤ Qb) :
    ‖Qw N (uTil N J ty i)‖ ≤ (C + Rφ * Yb * s2) * Qb := by
  set y := chainVec N J i with hy
  set φ := G2S4a.phi1 N J with hφ
  set u := ⟪φ, Khalf N J y⟫_ℝ with hudef
  have hyH : y ∈ Hinv N := chainVec_mem J i
  rw [uTil_hor_eq ty τ i hL1 hLE]
  rw [map_smul, map_sub, map_smul, Qw_RKhalf hN hJ τ y hyH, Qw_Khalf hN hJ y hyH, norm_smul, norm_inv,
    Real.norm_eq_abs]
  have hR := RKhalf_level2 hN hJ τ C hC0 hcoef (Qw N y) (Qw_mem hN y) (Qw_orth hN y)
  have hK := norm_Khalf_level2 hN hJ hJ1 (Qw N y) (Qw_mem hN y) (Qw_orth hN y)
  have hce : |⟪φ, RKhalf N J τ y⟫_ℝ / u| ≤ Rφ * Yb := by
    rw [abs_div, div_le_iff₀ hu, ← sa_inner _ (RKhalf_isSelfAdjoint hN hJ τ)]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hRφ0 : 0 ≤ Rφ := le_trans (norm_nonneg _) hRφ
    calc ‖RKhalf N J τ φ‖ * ‖y‖ ≤ Rφ * (Yb * |u|) := mul_le_mul hRφ hY (norm_nonneg _) hRφ0
      _ = Rφ * Yb * |u| := by ring
  have hQy := norm_nonneg (Qw N y)
  have hRφY : 0 ≤ Rφ * Yb := le_trans (abs_nonneg _) hce
  have hs20 : 0 ≤ s2 := le_trans (Real.sqrt_nonneg _) hs2
  have hnum : ‖RKhalf N J τ (Qw N y) - (⟪φ, RKhalf N J τ y⟫_ℝ / u) • Khalf N J (Qw N y)‖ ≤
      (C + Rφ * Yb * s2) * ‖Qw N y‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have t2 : |⟪φ, RKhalf N J τ y⟫_ℝ / u| * ‖Khalf N J (Qw N y)‖ ≤ (Rφ * Yb) * (s2 * ‖Qw N y‖) :=
      mul_le_mul hce (hK.trans (mul_le_mul_of_nonneg_right hs2 hQy)) (norm_nonneg _) hRφY
    nlinarith [hR, t2]
  calc |u|⁻¹ * ‖RKhalf N J τ (Qw N y) - (⟪φ, RKhalf N J τ y⟫_ℝ / u) • Khalf N J (Qw N y)‖
      ≤ |u|⁻¹ * ((C + Rφ * Yb * s2) * ‖Qw N y‖) := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hu.le)
    _ = (C + Rφ * Yb * s2) * (‖Qw N y‖ / |u|) := by rw [div_eq_inv_mul]; ring
    _ ≤ (C + Rφ * Yb * s2) * Qb := by
        refine mul_le_mul_of_nonneg_left ?_ (by nlinarith [hRφY, hs20])
        rw [div_le_iff₀ hu]; exact hQ

/-- the R_τK^{1/2} coefficients on the four states -/
theorem cR_sIdx (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (τ : Fin 3) (U0 U1 : ℝ) (hk0 : kConc N 0 J ≤ U0)
    (hk1 : kConc N 1 J ≤ U1 * J) :
    J ^ 2 * cR N J τ (sIdx 0) ^ 2 ≤ J ^ 4 / (N : ℝ) ^ 2 * U0 ^ 3 ∧
    ∀ i : Fin 4, i ≠ 0 → J ^ 2 * cR N J τ (sIdx i) ^ 2 ≤ (1 + J ^ 2 / ((N : ℝ) + 2)) ^ 2 * ((U1 * J) ^ 2 * U0) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have k0 := (kConc_pos hN 0 hJ).le
  have k1 := (kConc_pos hN 1 hJ).le
  have r0 := J_rate_le hN hJ 0
  have r1 := J_rate_le hN hJ 1
  have q0 := mul_nonneg hJ.le (rate_nonneg hN hJ 0)
  have q1 := mul_nonneg hJ.le (rate_nonneg hN hJ 1)
  push_cast at r0 r1
  have hR0 : (J * rate N 0 J) ^ 2 ≤ (J ^ 2 / N) ^ 2 := pow_le_pow_left₀ q0 (by simpa using r0) 2
  have hRl : ∀ l : ℕ, l ≤ 1 → (J * rate N l J) ^ 2 ≤ (1 + J ^ 2 / ((N : ℝ) + 2)) ^ 2 := by
    intro l hl
    interval_cases l
    · refine pow_le_pow_left₀ q0 (le_trans (by simpa using r0) ?_) 2
      have : J ^ 2 / N ≤ 1 := by rw [div_le_one (by linarith)]; nlinarith [hJ.le]
      have : 0 ≤ J ^ 2 / ((N : ℝ) + 2) := by positivity
      linarith
    · refine pow_le_pow_left₀ q1 (le_trans r1 (le_of_eq ?_)) 2
      ring
  have hK3 : kConc N 0 J ^ 3 ≤ U0 ^ 3 := pow_le_pow_left₀ k0 hk0 3
  have hK1 : kConc N 1 J ^ 2 ≤ (U1 * J) ^ 2 := pow_le_pow_left₀ k1 hk1 2
  constructor
  · have e := cR_sq hN hJ τ (sIdx 0)
    have hs : ∀ r, sIdx 0 r = 0 := fun r => by fin_cases r <;> rfl
    simp only [hs] at e
    rw [e]
    have : J ^ 2 * (rate N 0 J ^ 2 * (kConc N 0 J * kConc N 0 J * kConc N 0 J)) =
        (J * rate N 0 J) ^ 2 * kConc N 0 J ^ 3 := by ring
    rw [this]
    calc (J * rate N 0 J) ^ 2 * kConc N 0 J ^ 3 ≤ (J ^ 2 / N) ^ 2 * U0 ^ 3 :=
          mul_le_mul hR0 hK3 (by positivity) (by positivity)
      _ = J ^ 4 / (N : ℝ) ^ 2 * U0 ^ 3 := by ring
  · intro i hi
    have e := cR_sq hN hJ τ (sIdx i)
    have hτ : sIdx i τ ≤ 1 := by fin_cases i <;> fin_cases τ <;> decide
    have hprod : kConc N (sIdx i 0) J * kConc N (sIdx i 1) J * kConc N (sIdx i 2) J =
        kConc N 1 J ^ 2 * kConc N 0 J := by
      fin_cases i
      · exact absurd rfl hi
      · show kConc N 1 J * kConc N 1 J * kConc N 0 J = _; ring
      · show kConc N 1 J * kConc N 0 J * kConc N 1 J = _; ring
      · show kConc N 0 J * kConc N 1 J * kConc N 1 J = _; ring
    rw [e, hprod]
    have : J ^ 2 * (rate N (sIdx i τ) J ^ 2 * (kConc N 1 J ^ 2 * kConc N 0 J)) =
        (J * rate N (sIdx i τ) J) ^ 2 * (kConc N 1 J ^ 2 * kConc N 0 J) := by ring
    rw [this]
    exact mul_le_mul (hRl _ hτ) (mul_le_mul hK1 hk0 k0 (sq_nonneg _)) (by positivity) (by positivity)

end G2S1W
