/-
G2S1.W3E5b (W3d;: (E5) tools for the vertical types.
For x = u⁻¹K^{1/2}(X - c)VK^{1/2}h = u⁻¹(T_Xh - cTh) with u = ⟨φ_1, Th⟩ = λ_1⟨φ_1, h⟩ and g = coord h/⟨φ_1, h⟩:
coord x = λ_1⁻¹(M_X g + X_Q - c(M g + T_Q)), X_Q = coord(T_XQ_wh)/⟨φ_1, h⟩, T_Q = coord(TQ_wh)/⟨φ_1, h⟩ (ver_coord). In a direction
ψ_l ⊥ ψ_1 with Mψ_l = μ_lψ_l, ⟨ψ_l, coord x⟩ ∓ ⟨ψ_l, ũ^(a) of the model⟩ needs only δ = g ∓ ψ_1, |λ_1⁻¹ - μ_1⁻¹| and the couplings
‖PT_XQ‖ ≤ ‖QT_XP‖, ‖PTQ‖ ≤ ‖QTP‖ (adjoints, Pw_adj_le), which are O(J³) and O(J⁴) (ver_alg).
-/
import G2S1.W3E5a

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem TX_symm (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Lp ℝ 2 (mu3 N)) :
    ⟪TX N J x, y⟫_ℝ = ⟪x, TX N J y⟫_ℝ := by
  show ⟪Khalf N J (mop (mu3 N) (vJ N J * XC N) (Khalf N J x)), y⟫_ℝ =
    ⟪x, Khalf N J (mop (mu3 N) (vJ N J * XC N) (Khalf N J y))⟫_ℝ
  rw [sa_inner _ (Khalf_isSelfAdjoint hN hJ), sa_inner _ (mop_isSelfAdjoint (mu3 N) (vJ N J * XC N)),
    sa_inner _ (Khalf_isSelfAdjoint hN hJ)]

theorem MXw_coordw (J : ℝ) (x : Lp ℝ 2 (mu3 N)) : MXw N J (coordw N x) = coordw N (TX N J (Pw N x)) := by
  ext i
  rw [MXw_apply, coordw_apply, Pw_apply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right, coordw_apply, mul_comm]

theorem coordw_add (x y : Lp ℝ 2 (mu3 N)) : coordw N (x + y) = coordw N x + coordw N y := by
  ext k; simp only [coordw_apply, PiLp.add_apply, inner_add_right]

theorem coordw_split_TX (J : ℝ) (h : Lp ℝ 2 (mu3 N)) (hh : h ∈ Hinv N) :
    coordw N (TX N J h) = MXw N J (coordw N h) + coordw N (TX N J (Qw N h)) := by
  rw [MXw_coordw, ← coordw_add, ← map_add, Pw_add_Qw h hh]

theorem coordw_split_T (J : ℝ) (h : Lp ℝ 2 (mu3 N)) (hh : h ∈ Hinv N) :
    coordw N (Top N J h) = Mw N J (coordw N h) + coordw N (Top N J (Qw N h)) := by
  rw [Mw_coordw, ← coordw_add, ← map_add, Pw_add_Qw h hh]

/-- ‖P(Aq)‖ ≤ C‖q‖ for q in the range of Q_w, if A is symmetric and ‖Q_w(Ap)‖ ≤ C‖p‖ on H_4 -/
theorem Pw_adj_le (hN : 2 ≤ N) (A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N))
    (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (C : ℝ) (hC : ∀ p, p ∈ H4 N → ‖Qw N (A p)‖ ≤ C * ‖p‖)
    (q : Lp ℝ 2 (mu3 N)) : ‖Pw N (A (Qw N q))‖ ≤ C * ‖Qw N q‖ := by
  have hC0 : 0 ≤ C := by
    have h := hC (eL N 0) (eL_mem_H4 0)
    rw [(eL_orthonormal' hN).1 0, mul_one] at h
    exact (norm_nonneg _).trans h
  have hq : ∀ z, ⟪z, Qw N q⟫_ℝ = ⟪Qw N z, Qw N q⟫_ℝ := fun z => by rw [Qw_symm, Qw_Qw hN]
  have e1 : ‖Pw N (A (Qw N q))‖ ^ 2 = ⟪A (Pw N (A (Qw N q))), Qw N q⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, Pw_symm, Pw_Pw hN, hA, real_inner_comm]
  have key : ‖Pw N (A (Qw N q))‖ * ‖Pw N (A (Qw N q))‖ ≤ ‖Pw N (A (Qw N q))‖ * (C * ‖Qw N q‖) := by
    have h2 : ‖Pw N (A (Qw N q))‖ ^ 2 ≤ C * ‖Pw N (A (Qw N q))‖ * ‖Qw N q‖ := by
      rw [e1, hq]
      refine (real_inner_le_norm _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (hC _ (Pw_mem_H4 _)) (norm_nonneg _)
    nlinarith [h2]
  rcases (norm_nonneg (Pw N (A (Qw N q)))).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left key h0

/-- **‖QT_XP‖ on H_4**: ‖Q_wT_Xp‖ ≤ √κ_2(κ_0A² + κ_1e^{4J})^{1/2}‖p‖ with A ≥ ‖Q_w(XVe_0)‖ -/
theorem Qw_TX_H4 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (A : ℝ)
    (hA : ‖Qw N (XVop N J (eL N 0))‖ ≤ A) (p : Lp ℝ 2 (mu3 N)) (hp : p ∈ H4 N) :
    ‖Qw N (TX N J p)‖ ≤ Real.sqrt (kap2 N J) *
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
  have hw : XVop N J (Khalf N J p) ∈ Hinv N :=
    mopIns_mem J (XC N) (fun A' x => XC_rot A' x) _ (Khalf_mem hN hJ _ hpH)
  have hv : ‖vJ N J * XC N‖ ≤ Real.exp (2 * J) := by
    have h0 := norm_vJXc hN hJ.le 0
    rwa [zero_smul, sub_zero, abs_zero, add_zero, mul_one] at h0
  show ‖Qw N (Khalf N J (XVop N J (Khalf N J p)))‖ ≤ _
  rw [Qw_Khalf hN hJ _ hw]
  refine (norm_Khalf_level2 hN hJ hJ1 _ (Qw_mem hN _) (Qw_orth hN _)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [hK, map_add (XVop N J), map_smul (XVop N J), map_smul (XVop N J), map_add (Qw N), map_smul (Qw N),
    map_smul (Qw N)]
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have t1 : ‖(Real.sqrt (kap0 N J) * p0) • Qw N (XVop N J (eL N 0))‖ ≤ Real.sqrt (kap0 N J) * A * |p0| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := mul_le_mul_of_nonneg_left hA (mul_nonneg (Real.sqrt_nonneg (kap0 N J)) (abs_nonneg p0))
    linarith
  have t2 : ‖Real.sqrt (kap1 N J) • Qw N (XVop N J (p - p0 • eL N 0))‖ ≤
      Real.sqrt (kap1 N J) * Real.exp (2 * J) * ‖p - p0 • eL N 0‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_Qw_le hN _).trans ?_) (Real.sqrt_nonneg _)
    show ‖mop (mu3 N) (vJ N J * XC N) (p - p0 • eL N 0)‖ ≤ _
    exact (norm_mop_apply_le _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have hnp : ‖p‖ = Real.sqrt (|p0| ^ 2 + ‖p - p0 • eL N 0‖ ^ 2) := by
    have h0 : ⟪p0 • eL N 0, p - p0 • eL N 0⟫_ℝ = 0 := by rw [real_inner_smul_left, hp1e, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    have hs : p0 • eL N 0 + (p - p0 • eL N 0) = p := by abel
    rw [hs, norm_smul, Real.norm_eq_abs, (eL_orthonormal' hN).1 0, mul_one] at h
    have h2 : ‖p‖ ^ 2 = |p0| ^ 2 + ‖p - p0 • eL N 0‖ ^ 2 := by nlinarith [h]
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  have hκ0 : 0 ≤ kap0 N J := by unfold kap0; exact pow_nonneg (kConc_pos hN 0 hJ).le 3
  have hκ1 : 0 ≤ kap1 N J := by unfold kap1; exact mul_nonneg (sq_nonneg _) (kConc_pos hN 0 hJ).le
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

/-- ‖QTP‖ on H_4: ‖Q_wTp‖ ≤ √κ_2(κ_0ρ_2² + κ_1(2J + ρ_2)²)^{1/2}‖p‖ -/
theorem Qw_T_H4 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (p : Lp ℝ 2 (mu3 N)) (hp : p ∈ H4 N) :
    ‖Qw N (Top N J p)‖ ≤ Real.sqrt (kap2 N J) *
      (Real.sqrt (kap0 N J * rho2 J ^ 2 + kap1 N J * (2 * J + rho2 J) ^ 2) * ‖p‖) := by
  have hpH : p ∈ Hinv N := by rw [← Pw_of_mem_H4 hN p hp]; exact Pw_mem hN p
  have hw : Vop N J (Khalf N J p) ∈ Hinv N := Vop_mem J _ (Khalf_mem hN hJ _ hpH)
  show ‖Qw N (Khalf N J (Vop N J (Khalf N J p)))‖ ≤ _
  rw [Qw_Khalf hN hJ _ hw]
  refine (norm_Khalf_level2 hN hJ hJ1 _ (Qw_mem hN _) (Qw_orth hN _)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h3 := Qw_V_Khalf hN hJ hJ1 p hpH
  rw [Qw_of_H4 hN p hp, norm_zero, mul_zero, mul_zero, add_zero] at h3
  refine h3.trans ?_
  have hp1 : Pw N p - ⟪eL N 0, p⟫_ℝ • eL N 0 = p - ⟪eL N 0, p⟫_ℝ • eL N 0 := by rw [Pw_of_mem_H4 hN p hp]
  rw [hp1]
  have hp1e : ⟪eL N 0, p - ⟪eL N 0, p⟫_ℝ • eL N 0⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, e0_inner_self hN]; ring
  have hnp : ‖p‖ = Real.sqrt (|⟪eL N 0, p⟫_ℝ| ^ 2 + ‖p - ⟪eL N 0, p⟫_ℝ • eL N 0‖ ^ 2) := by
    have h0 : ⟪⟪eL N 0, p⟫_ℝ • eL N 0, p - ⟪eL N 0, p⟫_ℝ • eL N 0⟫_ℝ = 0 := by
      rw [real_inner_smul_left, hp1e, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    have hs : ⟪eL N 0, p⟫_ℝ • eL N 0 + (p - ⟪eL N 0, p⟫_ℝ • eL N 0) = p := by abel
    rw [hs, norm_smul, Real.norm_eq_abs, (eL_orthonormal' hN).1 0, mul_one] at h
    have h2 : ‖p‖ ^ 2 = |⟪eL N 0, p⟫_ℝ| ^ 2 + ‖p - ⟪eL N 0, p⟫_ℝ • eL N 0‖ ^ 2 := by nlinarith [h]
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  have hκ0 : 0 ≤ kap0 N J := by unfold kap0; exact pow_nonneg (kConc_pos hN 0 hJ).le 3
  have hκ1 : 0 ≤ kap1 N J := by unfold kap1; exact mul_nonneg (sq_nonneg _) (kConc_pos hN 0 hJ).le
  have hρ0 := rho2_nonneg hJ.le
  have ha : (Real.sqrt (kap0 N J) * rho2 J) ^ 2 = kap0 N J * rho2 J ^ 2 := by rw [mul_pow, Real.sq_sqrt hκ0]
  have hc : (Real.sqrt (kap1 N J) * (2 * J + rho2 J)) ^ 2 = kap1 N J * (2 * J + rho2 J) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hκ1]
  have key : Real.sqrt (kap0 N J) * rho2 J * |⟪eL N 0, p⟫_ℝ| +
      Real.sqrt (kap1 N J) * (2 * J + rho2 J) * ‖p - ⟪eL N 0, p⟫_ℝ • eL N 0‖ ≤
      Real.sqrt ((Real.sqrt (kap0 N J) * rho2 J) ^ 2 + (Real.sqrt (kap1 N J) * (2 * J + rho2 J)) ^ 2) *
        Real.sqrt (|⟪eL N 0, p⟫_ℝ| ^ 2 + ‖p - ⟪eL N 0, p⟫_ℝ • eL N 0‖ ^ 2) := by
    rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (Real.sqrt (kap0 N J) * rho2 J * ‖p - ⟪eL N 0, p⟫_ℝ • eL N 0‖ -
      Real.sqrt (kap1 N J) * (2 * J + rho2 J) * |⟪eL N 0, p⟫_ℝ|)]
  rw [ha, hc, ← hnp] at key
  have e : Real.sqrt (kap0 N J) * |⟪eL N 0, p⟫_ℝ| * rho2 J +
      Real.sqrt (kap1 N J) * (2 * J + rho2 J) * ‖p - ⟪eL N 0, p⟫_ℝ • eL N 0‖ =
      Real.sqrt (kap0 N J) * rho2 J * |⟪eL N 0, p⟫_ℝ| +
      Real.sqrt (kap1 N J) * (2 * J + rho2 J) * ‖p - ⟪eL N 0, p⟫_ℝ • eL N 0‖ := by ring
  linarith [key, e]

/-- the coordinates of the vertical vector x = u⁻¹K^{1/2}(X - c)VK^{1/2}h -/
theorem ver_coord (hN : 2 ≤ N) {J : ℝ} (h : Lp ℝ 2 (mu3 N)) (hh : h ∈ Hinv N) (c lam : ℝ)
    (hlam : ⟪G2S4a.phi1 N J, Top N J h⟫_ℝ = lam * ⟪G2S4a.phi1 N J, h⟫_ℝ) (hφh : ⟪G2S4a.phi1 N J, h⟫_ℝ ≠ 0)
    (hlam0 : lam ≠ 0) :
    coordw N ((⟪G2S4a.phi1 N J, Top N J h⟫_ℝ)⁻¹ • Khalf N J (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J h))) =
      lam⁻¹ • (MXw N J ((⟪G2S4a.phi1 N J, h⟫_ℝ)⁻¹ • coordw N h) +
        (⟪G2S4a.phi1 N J, h⟫_ℝ)⁻¹ • coordw N (TX N J (Qw N h)) -
        c • (Mw N J ((⟪G2S4a.phi1 N J, h⟫_ℝ)⁻¹ • coordw N h) +
          (⟪G2S4a.phi1 N J, h⟫_ℝ)⁻¹ • coordw N (Top N J (Qw N h)))) := by
  have hx : Khalf N J (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J h)) = TX N J h - c • Top N J h := by
    have key : mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J h) =
        mop (mu3 N) (vJ N J * XC N) (Khalf N J h) - c • mop (mu3 N) (vJ N J) (Khalf N J h) := by
      have e : vJ N J * (XC N - c • 1) = vJ N J * XC N + (-c) • vJ N J := by
        rw [mul_sub, mul_smul_comm, mul_one, neg_smul, ← sub_eq_add_neg]
      rw [e, mop_add_v, mop_smul_v, neg_smul, ← sub_eq_add_neg]
    rw [key, map_sub, map_smul]; rfl
  rw [hx, hlam, coordw_smul, coordw_sub, coordw_smul, coordw_split_TX J h hh, coordw_split_T J h hh,
    map_smul, map_smul]
  ext k
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp

/-- **the vertical comparison with the deep model** (linear algebra on ℝ⁴) -/
theorem ver_alg (MX M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (hM : M.IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ) (μ : Fin 4 → ℝ) (heig : ∀ k, M (ψ k) = μ k • ψ k)
    (l : Fin 4) (hl : l ≠ 0) (g XQ TQ : EuclideanSpace ℝ (Fin 4)) (c lam σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    |⟪ψ l, lam⁻¹ • (MX g + XQ - c • (M g + TQ))⟫_ℝ -
        σ * ⟪ψ l, (1 / μ 0) • (MX (ψ 0) - (⟪ψ 0, MX (ψ 0)⟫_ℝ / μ 0) • M (ψ 0))⟫_ℝ| ≤
      |⟪ψ l, MX (ψ 0)⟫_ℝ| * |lam⁻¹ - (μ 0)⁻¹| +
        |lam⁻¹| * (‖MX (g - σ • ψ 0)‖ + ‖XQ‖ + |c| * |μ l| * ‖g - σ • ψ 0‖ + |c| * ‖TQ‖) := by
  have hl0 : ⟪ψ l, ψ 0⟫_ℝ = 0 := hon.2 hl
  have hMψ0 : ⟪ψ l, M (ψ 0)⟫_ℝ = 0 := by rw [heig 0, real_inner_smul_right, hl0, mul_zero]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = g - σ • ψ 0 := ⟨_, rfl⟩
  have hg : g = δ + σ • ψ 0 := by rw [hδ]; abel
  have hMg : ⟪ψ l, M g⟫_ℝ = μ l * ⟪ψ l, δ⟫_ℝ := by
    rw [← hM (ψ l) g, heig l, real_inner_smul_left, hg, inner_add_right, real_inner_smul_right, hl0]; ring
  have hMXg : ⟪ψ l, MX g⟫_ℝ = ⟪ψ l, MX δ⟫_ℝ + σ * ⟪ψ l, MX (ψ 0)⟫_ℝ := by
    rw [hg, map_add, map_smul, inner_add_right, real_inner_smul_right]
  have hmod : ⟪ψ l, (1 / μ 0) • (MX (ψ 0) - (⟪ψ 0, MX (ψ 0)⟫_ℝ / μ 0) • M (ψ 0))⟫_ℝ =
      (μ 0)⁻¹ * ⟪ψ l, MX (ψ 0)⟫_ℝ := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hMψ0]; ring
  have hv : ⟪ψ l, lam⁻¹ • (MX g + XQ - c • (M g + TQ))⟫_ℝ =
      lam⁻¹ * (⟪ψ l, MX g⟫_ℝ + ⟪ψ l, XQ⟫_ℝ - c * (⟪ψ l, M g⟫_ℝ + ⟪ψ l, TQ⟫_ℝ)) := by
    rw [real_inner_smul_right, inner_sub_right, inner_add_right, real_inner_smul_right, inner_add_right]
  rw [hv, hmod, hMXg, hMg, ← hδ]
  have e : lam⁻¹ * (⟪ψ l, MX δ⟫_ℝ + σ * ⟪ψ l, MX (ψ 0)⟫_ℝ + ⟪ψ l, XQ⟫_ℝ -
      c * (μ l * ⟪ψ l, δ⟫_ℝ + ⟪ψ l, TQ⟫_ℝ)) - σ * ((μ 0)⁻¹ * ⟪ψ l, MX (ψ 0)⟫_ℝ) =
      σ * ⟪ψ l, MX (ψ 0)⟫_ℝ * (lam⁻¹ - (μ 0)⁻¹) +
        lam⁻¹ * (⟪ψ l, MX δ⟫_ℝ + ⟪ψ l, XQ⟫_ℝ - c * μ l * ⟪ψ l, δ⟫_ℝ - c * ⟪ψ l, TQ⟫_ℝ) := by ring
  rw [e]
  have hn : ∀ z : EuclideanSpace ℝ (Fin 4), |⟪ψ l, z⟫_ℝ| ≤ ‖z‖ := fun z =>
    (abs_real_inner_le_norm _ _).trans (by rw [hon.1 l, one_mul])
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have b1 : |σ * ⟪ψ l, MX (ψ 0)⟫_ℝ * (lam⁻¹ - (μ 0)⁻¹)| = |⟪ψ l, MX (ψ 0)⟫_ℝ| * |lam⁻¹ - (μ 0)⁻¹| := by
    rw [abs_mul, abs_mul, hσ1, one_mul]
  have b2 : |⟪ψ l, MX δ⟫_ℝ + ⟪ψ l, XQ⟫_ℝ - c * μ l * ⟪ψ l, δ⟫_ℝ - c * ⟪ψ l, TQ⟫_ℝ| ≤
      ‖MX δ‖ + ‖XQ‖ + |c| * |μ l| * ‖δ‖ + |c| * ‖TQ‖ := by
    have t1 := hn (MX δ)
    have t2 := hn XQ
    have t3' : |c * μ l * ⟪ψ l, δ⟫_ℝ| ≤ |c| * |μ l| * ‖δ‖ := by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hn δ) (by positivity)
    have t4' : |c * ⟪ψ l, TQ⟫_ℝ| ≤ |c| * ‖TQ‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hn TQ) (abs_nonneg _)
    calc _ ≤ |⟪ψ l, MX δ⟫_ℝ| + |⟪ψ l, XQ⟫_ℝ| + |c * μ l * ⟪ψ l, δ⟫_ℝ| + |c * ⟪ψ l, TQ⟫_ℝ| :=
          (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by linarith
  calc _ ≤ |σ * ⟪ψ l, MX (ψ 0)⟫_ℝ * (lam⁻¹ - (μ 0)⁻¹)| +
        |lam⁻¹ * (⟪ψ l, MX δ⟫_ℝ + ⟪ψ l, XQ⟫_ℝ - c * μ l * ⟪ψ l, δ⟫_ℝ - c * ⟪ψ l, TQ⟫_ℝ)| := abs_add_le _ _
    _ ≤ _ := by
        rw [b1, abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b2 (abs_nonneg _))

end G2S1W
