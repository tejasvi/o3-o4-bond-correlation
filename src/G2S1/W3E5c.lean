/-
G2S1.W3E5c (W3d;: the generic (E5) comparisons. In every direction ψ_l ⊥ ψ_1 the four-state
coordinates of ũ are compared with a deep model vector of Lemma A.3, and the centring constants drop out, so the model distance d
of the paper is not needed: the horizontal types against cvec ρ D_τ ψ_1 ψ_1 (e5_hor_gen), the vertical form against uaE
(e5_ver_gen). Also: w_l is sign-free in the eigenvector (perpPart_pm), the h parity â_3 = 0 (ahat_h_three), ‖T_{X,4}‖ ≤ κ_0e^{2J}
(MXw_norm_le), and δ_3 of the types t and bb from the h value of Lemma A.3 (d3_rel, d3t_num), a gap of Lemma A.3(a), which omits δ_3.
-/
import G2S1.W3E5b

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### Small tools -/

theorem perpPart_pm (ψ v : EuclideanSpace ℝ (Fin 4)) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    G2Num.Eigen.perpPart (s • ψ) v = G2Num.Eigen.perpPart ψ v := by
  have e : s * ⟪ψ, v⟫_ℝ * s = ⟪ψ, v⟫_ℝ := by rcases hs with rfl | rfl <;> ring
  unfold G2Num.Eigen.perpPart
  rw [real_inner_smul_left, smul_smul, e]

theorem inner_cvec_perp (ρ : ℝ) (D : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (ψ v : EuclideanSpace ℝ (Fin 4))
    (hv : ⟪v, v⟫_ℝ = 1) (hψ : ⟪ψ, v⟫_ℝ = 0) : ⟪ψ, cvec ρ D v v⟫_ℝ = ρ * ⟪ψ, D v⟫_ℝ := by
  rw [cvec, hv, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hψ]
  ring

/-- ‖T_{X,4}v‖ ≤ κ_0e^{2J}‖v‖ -/
theorem MXw_norm_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J)
    (hk10 : kap1 N J ≤ kap0 N J) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖MXw N J v‖ ≤ Real.sqrt (kap0 N J) * (Real.exp (2 * J) * Real.sqrt (kap0 N J)) * ‖v‖ := by
  have e : MXw N J v = coordw N (TX N J (embw N v)) := by
    conv_lhs => rw [← coordw_embw hN v]
    rw [MXw_coordw, Pw_of_mem_H4 hN _ (embw_mem_H4 v)]
  rw [e, norm_coordw hN]
  refine (norm_Pw_le hN _).trans ((norm_TX_le hN hJ hJ1 hk21 hk10 _ (embw_mem hN v)).trans (le_of_eq ?_))
  rw [norm_embw hN]
  ring

/-! ### δ_3 of the horizontal types t and bb from the h value -/

/-- ⟨ψ_2, ũ^h⟩ = 2 r cos x ⟨ψ_3, ũ^t⟩ and ⟨ψ_3, ũ^bb⟩ = -⟨ψ_3, ũ^t⟩ for the deep model vectors (ψ_1 = n(1, β, γ, β)) -/
theorem d3_rel (ρ n β γ p r x : ℝ) (h00 : ⟪n • v4 1 β γ β, n • v4 1 β γ β⟫_ℝ = 1)
    (h10 : ⟪v4 p (r * Real.cos x / Real.sqrt 2) (r * Real.sin x) (r * Real.cos x / Real.sqrt 2), n • v4 1 β γ β⟫_ℝ = 0)
    (h20 : ⟪v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)), n • v4 1 β γ β⟫_ℝ = 0) :
    ⟪v4 p (r * Real.cos x / Real.sqrt 2) (r * Real.sin x) (r * Real.cos x / Real.sqrt 2),
        cvec ρ Dh (n • v4 1 β γ β) (n • v4 1 β γ β)⟫_ℝ =
      2 * (r * Real.cos x) * ⟪v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)), cvec ρ Dt (n • v4 1 β γ β) (n • v4 1 β γ β)⟫_ℝ ∧
    ⟪v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)), cvec ρ Dbb (n • v4 1 β γ β) (n • v4 1 β γ β)⟫_ℝ =
      -⟪v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)), cvec ρ Dt (n • v4 1 β γ β) (n • v4 1 β γ β)⟫_ℝ := by
  rw [inner_cvec_perp ρ Dh _ _ h00 h10, inner_cvec_perp ρ Dt _ _ h00 h20, inner_cvec_perp ρ Dbb _ _ h00 h20, v4_smul,
    Dh_v4, Dt_v4, Dbb_v4, inner_v4, inner_v4, inner_v4]
  constructor <;> ring

/-- the arithmetic of δ_3 = (2 + y)/(2 r cos(π/4 + ε)) - √2 -/
theorem d3t_num {J y r ε A : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hr : 1 - J ^ 4 ≤ r) (hr1 : r ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ J) (hA : 0 ≤ A) (hy1 : -(A * J) ≤ y) (hy2 : y + 2 * ε ≤ A * J) :
    |(2 + y) / (2 * (r * Real.cos (Real.pi / 4 + ε))) - Real.sqrt 2| ≤ 3 / 4 * (A + 2 * J) * J := by
  have hc2 : Real.cos (Real.pi / 4 + ε) = Real.sqrt 2 / 2 * (Real.cos ε - Real.sin ε) := by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hs0 : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith [Real.pi_gt_three])
  have hs1 : Real.sin ε ≤ ε := Real.sin_le hε0
  have hc0 : 1 - ε ^ 2 / 2 ≤ Real.cos ε := Real.one_sub_sq_div_two_le_cos
  have hc1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
  have hJ2 : J ^ 2 ≤ J / 100 := by nlinarith
  have hJ4 : J ^ 4 ≤ J ^ 2 / 10000 := by nlinarith [sq_nonneg J, pow_pos hJ 2]
  have hε2 : ε ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have hr0 : 0 ≤ r := by nlinarith
  have hr' : 9999 / 10000 ≤ r := by nlinarith
  have hcs : 989 / 1000 ≤ Real.cos ε - Real.sin ε := by nlinarith
  have h2l : 1414 / 1000 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  set D := r * (Real.cos ε - Real.sin ε) with hD
  have hDl : 98 / 100 ≤ D := by
    have := mul_le_mul hr' hcs (by norm_num) hr0
    linarith
  have hQ : 2 * (r * Real.cos (Real.pi / 4 + ε)) = Real.sqrt 2 * D := by rw [hc2, hD]; ring
  rw [hQ]
  have hQ0 : 0 < Real.sqrt 2 * D := by positivity
  have hss : Real.sqrt 2 * (Real.sqrt 2 * D) = 2 * D := by
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have e : (2 + y) / (Real.sqrt 2 * D) - Real.sqrt 2 = (2 + y - 2 * D) / (Real.sqrt 2 * D) := by
    rw [eq_div_iff hQ0.ne', sub_mul, div_mul_cancel₀ _ hQ0.ne', hss]
  rw [e, abs_div, abs_of_pos hQ0, div_le_iff₀ hQ0]
  have hrs : r * Real.sin ε ≤ ε := (mul_le_of_le_one_left hs0 hr1).trans hs1
  have hrs0 : 0 ≤ r * Real.sin ε := mul_nonneg hr0 hs0
  have hrc : (1 - J ^ 4) * (1 - ε ^ 2 / 2) ≤ r * Real.cos ε :=
    mul_le_mul hr hc0 (by nlinarith) hr0
  have hrc1 : r * Real.cos ε ≤ 1 := mul_le_one₀ hr1 (by nlinarith) hc1
  have hnum : |2 + y - 2 * D| ≤ (A + 2 * J) * J := by
    rw [abs_le, hD]
    constructor
    · nlinarith [mul_nonneg hA hJ.le]
    · nlinarith [mul_nonneg (pow_nonneg hJ.le 4) (sq_nonneg ε)]
  have hAJ : 0 ≤ (A + 2 * J) * J := by positivity
  have hQl : 4 / 3 ≤ Real.sqrt 2 * D := by nlinarith [mul_le_mul h2l hDl (by norm_num) (Real.sqrt_nonneg 2)]
  nlinarith [mul_le_mul_of_nonneg_left hQl hAJ]

/-! ### The horizontal comparison -/

/-- **the generic horizontal (E5) comparison** with the deep model cvec ρ D_τ ψ_1 ψ_1 in a direction ψ_k, k ≠ 0 -/
theorem e5_hor_gen (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (τ : Fin 3) (i : ℕ)
    (hL1 : L1 N J ty i = Khalf N J (chainVec N J i)) (hLE : LE N J ty i = RKhalf N J τ (chainVec N J i))
    (hu : ⟪G2S4a.phi1 N J, L1 N J ty i⟫_ℝ ≠ 0)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ) (k : Fin 4) (hk : k ≠ 0)
    (φ : Lp ℝ 2 (mu3 N)) (hφ : φ ∈ Hinv N) (hφ1 : ‖φ‖ = 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (C : ℝ)
    (hC : |rate N 0 J - ⟪G2S4a.phi1 N J, RKhalf N J τ (chainVec N J i)⟫_ℝ /
      ⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ| ≤ C) (hρ : 0 ≤ rhoE N J) :
    |(if 0 ≤ ⟪ψ k, coordw N φ⟫_ℝ then 1 else -1) * σ * ⟪φ, uTil N J ty i⟫_ℝ -
        ⟪ψ k, cvec (rhoE N J) (Drow τ) (ψ 0) (ψ 0)⟫_ℝ| ≤
      (C + rhoE N J * ‖Drow τ (ψ k)‖) * (‖coordw N (G2S4a.phi1 N J) - σ • ψ 0‖ + ‖epsL N J ty i‖) +
      ((‖G2Num.Eigen.perpPart (ψ k) (coordw N φ)‖ ^ 2 + ‖Qw N φ‖ ^ 2) * ‖uTil N J ty i‖ +
        ‖G2Num.Eigen.perpPart (ψ k) (coordw N φ)‖ * ‖uTil N J ty i‖ + ‖Qw N φ‖ * ‖Qw N (uTil N J ty i)‖) := by
  have hcw : ‖coordw N (uTil N J ty i)‖ ≤ ‖uTil N J ty i‖ := by
    rw [norm_coordw hN]; exact norm_Pw_le hN _
  have hgs := g_split hN ty i σ (ψ 0) hu
  rw [hL1] at hgs
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hD : |⟪ψ k, coordw N (uTil N J ty i)⟫_ℝ - σ * ⟪ψ k, cvec (rhoE N J) (Drow τ) (ψ 0) (ψ 0)⟫_ℝ| ≤
      (C + rhoE N J * ‖Drow τ (ψ k)‖) * (‖coordw N (G2S4a.phi1 N J) - σ • ψ 0‖ + ‖epsL N J ty i‖) := by
    rw [coordw_uTil_hor hN hJ ty τ i hL1 hLE]
    refine (hor_diff ψ hon k hk τ _ _ _ σ _).trans ?_
    rw [abs_of_nonneg hρ]
    exact mul_le_mul (by linarith) hgs (norm_nonneg _) (add_nonneg hC0 (mul_nonneg hρ (norm_nonneg _)))
  refine (e5_core hN φ (uTil N J ty i) hφ hφ1 (uTil_mem hN hJ ty i) (ψ k) (hon.1 k) σ _ _ hσ hD).trans ?_
  have hW := norm_nonneg (G2Num.Eigen.perpPart (ψ k) (coordw N φ))
  have h1 := mul_le_mul_of_nonneg_left hcw
    (add_nonneg (sq_nonneg ‖G2Num.Eigen.perpPart (ψ k) (coordw N φ)‖) (sq_nonneg ‖Qw N φ‖))
  have h2 := mul_le_mul_of_nonneg_left hcw hW
  linarith

/-! ### The vertical comparison -/

/-- **the generic vertical (E5) comparison** with the deep model uaE, for x = ⟨φ_1, Th⟩⁻¹K^{1/2}(X - c)VK^{1/2}h, h = T^i b -/
theorem e5_ver_gen (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) (c : ℝ) (x : Lp ℝ 2 (mu3 N))
    (hx : x = (⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ)⁻¹ •
      Khalf N J (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J ((Top N J ^ i) (bvec N J)))))
    (hxH : x ∈ Hinv N) (hu : ⟪G2S4a.phi1 N J, (Top N J ^ i) (bvec N J)⟫_ℝ ≠ 0)
    (hM : (Mw N J).IsSymmetric) (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw N J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) (k : Fin 4) (hk : k ≠ 0)
    (φ : Lp ℝ 2 (mu3 N)) (hφ : φ ∈ Hinv N) (hφ1 : ‖φ‖ = 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (KX CX CT C : ℝ) (hKX : ∀ v, ‖MXw N J v‖ ≤ KX * ‖v‖) (hCX0 : 0 ≤ CX) (hCT0 : 0 ≤ CT)
    (hCX : ∀ p, p ∈ H4 N → ‖Qw N (TX N J p)‖ ≤ CX * ‖p‖) (hCT : ∀ p, p ∈ H4 N → ‖Qw N (Top N J p)‖ ≤ CT * ‖p‖)
    (hc : |c| ≤ C) (hl : 1 ≤ lam N J 1) :
    |(if 0 ≤ ⟪ψ k, coordw N φ⟫_ℝ then 1 else -1) * σ * ⟪φ, x⟫_ℝ -
        ⟪ψ k, uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)⟫_ℝ| ≤
      (KX * |(lam N J 1)⁻¹ - (hM.eigenvalues finrank_euclideanSpace_fin 0)⁻¹| +
        ((KX + C * |hM.eigenvalues finrank_euclideanSpace_fin k|) *
            (‖coordw N (G2S4a.phi1 N J) - σ • ψ 0‖ + ‖epsL N J EType.t i‖) +
          (CX + C * CT) * (‖Qw N (G2S4a.phi1 N J)‖ + ‖epsL N J EType.t i‖))) +
      ((‖G2Num.Eigen.perpPart (ψ k) (coordw N φ)‖ ^ 2 + ‖Qw N φ‖ ^ 2) * ‖x‖ +
        ‖G2Num.Eigen.perpPart (ψ k) (coordw N φ)‖ * ‖x‖ + ‖Qw N φ‖ * ‖Qw N x‖) := by
  set h := (Top N J ^ i) (bvec N J) with hhdef
  have hhH : h ∈ Hinv N := Top_pow_mem hN hJ i _ (bvec_mem hN hJ)
  have hl0 : lam N J 1 ≠ 0 := by linarith
  have hT : Top N J (G2S4a.phi1 N J) = lam N J 1 • G2S4a.phi1 N J := Top_dPhi hN hJ 0
  have hlam : ⟪G2S4a.phi1 N J, Top N J h⟫_ℝ = lam N J 1 * ⟪G2S4a.phi1 N J, h⟫_ℝ := by
    rw [← sa_inner _ (Top_isSelfAdjoint hN hJ), hT, real_inner_smul_left]
  have hKX0 : 0 ≤ KX := by
    have := hKX (ψ 0); rw [hon.1 0, mul_one] at this; exact (norm_nonneg _).trans this
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hc
  obtain ⟨u, hud⟩ : ∃ u, u = ⟪G2S4a.phi1 N J, h⟫_ℝ := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hud]; exact hu
  -- the boundary vector g and the couplings
  have hL : L1 N J EType.t i = h := rfl
  have hgs := g_split hN EType.t i σ (ψ 0) (by rw [hL]; exact hu)
  rw [hL, ← hud] at hgs
  have hsplit : u⁻¹ • h = G2S4a.phi1 N J + epsL N J EType.t i := by
    have e := L1_decomp (G2S4a.phi1 N J) h hu
    rw [← hud] at e
    have e2 : eT (G2S4a.phi1 N J) h = epsL N J EType.t i := rfl
    conv_lhs => rw [e]
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hu0, one_smul, one_smul, e2]
  have hQh : |u|⁻¹ * ‖Qw N h‖ ≤ ‖Qw N (G2S4a.phi1 N J)‖ + ‖epsL N J EType.t i‖ := by
    have e : |u|⁻¹ * ‖Qw N h‖ = ‖Qw N (u⁻¹ • h)‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv]
    rw [e, hsplit, map_add]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _) (norm_Qw_le hN _))
  have hXQ : ‖u⁻¹ • coordw N (TX N J (Qw N h))‖ ≤ CX * (‖Qw N (G2S4a.phi1 N J)‖ + ‖epsL N J EType.t i‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, norm_coordw hN]
    have h1 := Pw_adj_le hN (TX N J) (TX_symm hN hJ) CX hCX h
    calc |u|⁻¹ * ‖Pw N (TX N J (Qw N h))‖ ≤ |u|⁻¹ * (CX * ‖Qw N h‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))
      _ = CX * (|u|⁻¹ * ‖Qw N h‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQh hCX0
  have hTQ : ‖u⁻¹ • coordw N (Top N J (Qw N h))‖ ≤ CT * (‖Qw N (G2S4a.phi1 N J)‖ + ‖epsL N J EType.t i‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, norm_coordw hN]
    have h1 := Pw_adj_le hN (Top N J) (fun a b => sa_inner _ (Top_isSelfAdjoint hN hJ) a b) CT hCT h
    calc |u|⁻¹ * ‖Pw N (Top N J (Qw N h))‖ ≤ |u|⁻¹ * (CT * ‖Qw N h‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))
      _ = CT * (|u|⁻¹ * ‖Qw N h‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQh hCT0
  have hli : |(lam N J 1)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_pos (by linarith)]; exact inv_le_one_of_one_le₀ hl
  -- the comparison in the direction ψ_k
  have hD : |⟪ψ k, coordw N x⟫_ℝ - σ * ⟪ψ k, uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)⟫_ℝ| ≤
      KX * |(lam N J 1)⁻¹ - (hM.eigenvalues finrank_euclideanSpace_fin 0)⁻¹| +
        ((KX + C * |hM.eigenvalues finrank_euclideanSpace_fin k|) *
            (‖coordw N (G2S4a.phi1 N J) - σ • ψ 0‖ + ‖epsL N J EType.t i‖) +
          (CX + C * CT) * (‖Qw N (G2S4a.phi1 N J)‖ + ‖epsL N J EType.t i‖)) := by
    rw [hx, ver_coord hN h hhH c (lam N J 1) hlam hu hl0, ← hud]
    refine (ver_alg (MXw N J) (Mw N J) hM ψ hon (hM.eigenvalues finrank_euclideanSpace_fin) heig k hk
      (u⁻¹ • coordw N h) (u⁻¹ • coordw N (TX N J (Qw N h))) (u⁻¹ • coordw N (Top N J (Qw N h))) c (lam N J 1) σ
      hσ).trans ?_
    have hm0 : |⟪ψ k, MXw N J (ψ 0)⟫_ℝ| ≤ KX := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hon.1 k, one_mul]
      have := hKX (ψ 0); rwa [hon.1 0, mul_one] at this
    have hmg : ‖MXw N J (u⁻¹ • coordw N h - σ • ψ 0)‖ ≤
        KX * (‖coordw N (G2S4a.phi1 N J) - σ • ψ 0‖ + ‖epsL N J EType.t i‖) :=
      (hKX _).trans (mul_le_mul_of_nonneg_left hgs hKX0)
    have hcg : |c| * |hM.eigenvalues finrank_euclideanSpace_fin k| * ‖u⁻¹ • coordw N h - σ • ψ 0‖ ≤
        C * |hM.eigenvalues finrank_euclideanSpace_fin k| *
          (‖coordw N (G2S4a.phi1 N J) - σ • ψ 0‖ + ‖epsL N J EType.t i‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) hgs (norm_nonneg _)
        (mul_nonneg hC0 (abs_nonneg _))
    have hct : |c| * ‖u⁻¹ • coordw N (Top N J (Qw N h))‖ ≤
        C * (CT * (‖Qw N (G2S4a.phi1 N J)‖ + ‖epsL N J EType.t i‖)) :=
      mul_le_mul hc hTQ (norm_nonneg _) hC0
    have hS : 0 ≤ ‖MXw N J (u⁻¹ • coordw N h - σ • ψ 0)‖ + ‖u⁻¹ • coordw N (TX N J (Qw N h))‖ +
        |c| * |hM.eigenvalues finrank_euclideanSpace_fin k| * ‖u⁻¹ • coordw N h - σ • ψ 0‖ +
        |c| * ‖u⁻¹ • coordw N (Top N J (Qw N h))‖ := by positivity
    have h1 := mul_le_mul hm0 (le_refl |(lam N J 1)⁻¹ - (hM.eigenvalues finrank_euclideanSpace_fin 0)⁻¹|)
      (abs_nonneg _) hKX0
    have h2 := mul_le_mul_of_nonneg_right hli hS
    linarith [hXQ]
  refine (e5_core hN φ x hφ hφ1 hxH (ψ k) (hon.1 k) σ _ _ hσ hD).trans ?_
  have hcw : ‖coordw N x‖ ≤ ‖x‖ := by rw [norm_coordw hN]; exact norm_Pw_le hN _
  have hW := norm_nonneg (G2Num.Eigen.perpPart (ψ k) (coordw N φ))
  have h1 := mul_le_mul_of_nonneg_left hcw
    (add_nonneg (sq_nonneg ‖G2Num.Eigen.perpPart (ψ k) (coordw N φ)‖) (sq_nonneg ‖Qw N φ‖))
  have h2 := mul_le_mul_of_nonneg_left hcw hW
  linarith

/-! ### The h parity: â_3 = 0 for the middle row -/

theorem kerC1_flip (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Col N) :
    kerC N J {1} (flipC N x, flipC N y) = kerC N J {1} (x, y) := by
  rw [kerC_apply hN hJ, kerC_apply hN hJ]
  unfold kerFn
  simp only [flipC_apply']
  refine Fintype.prod_equiv (Equiv.swap 0 2) _ _ (fun τ => ?_)
  fin_cases τ <;> simp [rowK, Equiv.swap_apply_def]

theorem flipL_RKhalf1 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (RKhalf N J 1 f) = RKhalf N J 1 (flipL N f) :=
  kop_comm_comp (mu3 N) (flipC N) mp_flipC (kerC N J {1}) (kerC1_flip hN hJ) f

theorem flipL_chainVec (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) : flipL N (chainVec N J i) = chainVec N J i := by
  cases i with
  | zero =>
    have e : Equiv.swap (1 : Fin 4) 3 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have h1 : flipL N (one N) = one N := by rw [← eL0_eq_one, flipL_eL hN, e]
    show flipL N (((Vop N J ∘L Kop N J) ^ 0) (Vop N J (one N))) = ((Vop N J ∘L Kop N J) ^ 0) (Vop N J (one N))
    rw [pow_zero, ContinuousLinearMap.one_apply, flipL_Vop, h1]
  | succ n => rw [chainVec_succ' hN hJ, flipL_Vop, flipL_Khalf hN hJ, flipL_Tpow_b hN hJ]

theorem uTil_h_flip (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) :
    flipL N (uTil N J EType.h i) = uTil N J EType.h i := by
  rw [uTil_hor_eq EType.h 1 i (L1_h hN hJ i) rfl, map_smul, map_sub, map_smul, flipL_RKhalf1 hN hJ,
    flipL_Khalf hN hJ, flipL_chainVec hN hJ]

/-- **â_3 = 0 for the type h** (φ_3 odd, ũ^h even under the top-bottom flip) -/
theorem ahat_h_three (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (h3 : flipL N (phi N J 3) = -phi N J 3) (i : ℕ) :
    ahat N J EType.h i 3 = 0 := by
  have e : ahat N J EType.h i 3 = -ahat N J EType.h i 3 := by
    unfold ahat
    conv_lhs => rw [← flipL_inner (phi N J 3) (uTil N J EType.h i), h3, uTil_h_flip hN hJ i, inner_neg_left]
  linarith

end G2S1W
