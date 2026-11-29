/-
G2S1.W3F0b (W3d;: the sides of F(0). P b = k_0^{7/2} b_end (coordw_bvec); the comparison of
p Pũ with the model of each edge: deep horizontal (side_hor), horizontal at the end with the end model (side_end), vertical
(side_ver), and the reflection for b (side_flip); the combination with F0_main (F0_combine).
-/
import G2S1.W3F0a

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem inner_e0_V_e0 (hN : 2 ≤ N) (J : ℝ) : ⟪eL N 0, Vop N J (eL N 0)⟫_ℝ = momJ N 0 J * momJ N 0 J := by
  have hV : Vop N J (eL N 0) = toL2 (mu3 N) (vJ N J) := by
    show mop (mu3 N) (vJ N J) (eL N 0) = _
    rw [eL0_eq_one, one, ← toL2_mul, mul_one]
  rw [hV, inner_eL_toL2]
  have e : ∀ x : Col N, eFn N 0 x * vJ N J x =
      Xf x ^ 0 * Yf x ^ 0 * Zf x ^ 0 * Real.exp (J * (Xf x + Yf x)) := fun x => by
    show 1 * Real.exp (J * (Xf x + Yf x)) = _; ring
  simp only [e]
  rw [col_mom hN J 0 0 0 (by norm_num)]
  rfl

/-- **P b = k_0^{7/2} b_end** -/
theorem coordw_bvec (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) :
    coordw N (bvec N J) = (momJ N 0 J ^ 3 * Real.sqrt (momJ N 0 J)) • bEnd N J := by
  have hk0 : 0 < momJ N 0 J := by rw [momJ_zero_eq hN]; exact kConc_pos hN 0 hJ
  have hk1 : 0 < momJ N 1 J := by rw [momJ_one_eq hN]; exact kConc_pos hN 1 hJ
  obtain ⟨h1, h2, h3⟩ := inner_eL_V_e0 hN J
  have h0 := inner_e0_V_e0 hN J
  have hs0 : Real.sqrt (momJ N 0 J ^ 3) = momJ N 0 J * Real.sqrt (momJ N 0 J) := by
    rw [show momJ N 0 J ^ 3 = momJ N 0 J ^ 2 * momJ N 0 J by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hk0.le]
  have hs1 : Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J) = momJ N 1 J * Real.sqrt (momJ N 0 J) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hk1.le]
  have hk : kap N J 0 = momJ N 0 J ^ 3 ∧ kap N J 1 = momJ N 1 J ^ 2 * momJ N 0 J ∧
      kap N J 2 = momJ N 1 J ^ 2 * momJ N 0 J ∧ kap N J 3 = momJ N 1 J ^ 2 * momJ N 0 J := ⟨rfl, rfl, rfl, rfl⟩
  have hb : bvec N J = Khalf N J (Vop N J (eL N 0)) := rfl
  rw [v4_eta (coordw N (bvec N J)), bEnd, v4_smul]
  simp only [coordw_apply]
  rw [hb, inner_eL_Khalf hN hJ 0, inner_eL_Khalf hN hJ 1, inner_eL_Khalf hN hJ 2, inner_eL_Khalf hN hJ 3, h0, h1, h2,
    h3, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, hs0, hs1]
  have hs : 0 < Real.sqrt (momJ N 0 J) := Real.sqrt_pos.mpr hk0
  congr 1 <;> field_simp <;> ring

/-! ### The comparisons of p Pũ with the models -/

theorem pp_of_orth (b x : EuclideanSpace ℝ (Fin 4)) (h : ⟪b, x⟫_ℝ = 0) : G2Num.Eigen.perpPart b x = x := by
  unfold G2Num.Eigen.perpPart; rw [h, zero_smul, sub_zero]

/-- the deep horizontal model -/
theorem side_hor (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (τ : Fin 3) (i : ℕ)
    (hL1 : L1 N J ty i = Khalf N J (chainVec N J i)) (hLE : LE N J ty i = RKhalf N J τ (chainVec N J i))
    (hu : ⟪G2S4a.phi1 N J, L1 N J ty i⟫_ℝ ≠ 0) (ψ0 : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ0‖ = 1) (σ C : ℝ)
    (hC : |rate N 0 J - ⟪G2S4a.phi1 N J, RKhalf N J τ (chainVec N J i)⟫_ℝ /
      ⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ| ≤ C) (hρ : 0 ≤ rhoE N J) :
    ‖G2Num.Eigen.perpPart ψ0 (coordw N (uTil N J ty i)) - σ • cvec (rhoE N J) (Drow τ) ψ0 ψ0‖ ≤
      (C + rhoE N J) * (‖coordw N (G2S4a.phi1 N J) - σ • ψ0‖ + ‖epsL N J ty i‖) := by
  have hbb : ⟪ψ0, ψ0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hψ]; norm_num
  have hm := pp_of_orth ψ0 (cvec (rhoE N J) (Drow τ) ψ0 ψ0) (inner_cvec _ _ _ _ (by rw [hbb]; norm_num))
  have hgs := g_split hN ty i σ ψ0 hu
  rw [hL1] at hgs
  rw [← hm, ← pp_smul, ← pp_sub, coordw_uTil_hor hN hJ ty τ i hL1 hLE]
  refine (pp_hor ψ0 _ hψ τ _ _ _ σ).trans ?_
  rw [abs_of_nonneg hρ]
  exact mul_le_mul (by linarith) hgs (norm_nonneg _) (by linarith [(abs_nonneg _).trans hC])

/-- the end model cvec ρ D ψ_1 b_end at the end of the chain (i = 0) -/
theorem side_end (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (τ : Fin 3)
    (hL1 : L1 N J ty 0 = Khalf N J (chainVec N J 0)) (hLE : LE N J ty 0 = RKhalf N J τ (chainVec N J 0))
    (hu : ⟪G2S4a.phi1 N J, L1 N J ty 0⟫_ℝ ≠ 0) (ψ0 : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ0‖ = 1) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (t R X1Qb X1Q : ℝ) (hB : ‖bEnd N J‖ ≤ 2) (hβ : 1 / 2 ≤ ⟪ψ0, bEnd N J⟫_ℝ)
    (hR : ‖rhoE N J • Drow τ (bEnd N J)‖ ≤ R) (ht : ‖coordw N (G2S4a.phi1 N J) - σ • ψ0‖ ≤ t) (ht1 : t ≤ 1 / 100)
    (hQb : |⟪Qw N (G2S4a.phi1 N J), Qw N (bvec N J)⟫_ℝ| / (momJ N 0 J ^ 3 * Real.sqrt (momJ N 0 J)) ≤ X1Qb)
    (hX1Qb : X1Qb ≤ 1 / 100) (hQu : |⟪Qw N (G2S4a.phi1 N J), Qw N (uTil N J ty 0)⟫_ℝ| ≤ X1Q) :
    ‖G2Num.Eigen.perpPart ψ0 (coordw N (uTil N J ty 0)) - σ • cvec (rhoE N J) (Drow τ) ψ0 (bEnd N J)‖ ≤
      100 * (t + X1Qb) * R + 5 * X1Q := by
  have hk0 : 0 < momJ N 0 J := by rw [momJ_zero_eq hN]; exact kConc_pos hN 0 hJ
  set k := momJ N 0 J ^ 3 * Real.sqrt (momJ N 0 J) with hkd
  have hk : 0 < k := by positivity
  have hb : Khalf N J (chainVec N J 0) = bvec N J := rfl
  have hbH : bvec N J ∈ Hinv N := bvec_mem hN hJ
  set u := ⟪G2S4a.phi1 N J, bvec N J⟫_ℝ with hud
  have hu' : u ≠ 0 := by rw [hud, ← hb, ← hL1]; exact hu
  have hβ0 : ⟪ψ0, bEnd N J⟫_ℝ ≠ 0 := by linarith
  -- Pũ = θ(A - κB)
  set θ := k / u with hθd
  set κ := ⟪G2S4a.phi1 N J, RKhalf N J τ (chainVec N J 0)⟫_ℝ / u - rate N 0 J with hκd
  have hcu : coordw N (uTil N J ty 0) = θ • (rhoE N J • Drow τ (bEnd N J) - κ • bEnd N J) := by
    rw [coordw_uTil_hor hN hJ ty τ 0 hL1 hLE, hb, coordw_bvec hN hJ, ← hkd]
    simp only [smul_smul, Drow_smul]
    rw [hθd, hκd, hud]
    module
  -- the model
  have hm := pp_of_orth ψ0 (cvec (rhoE N J) (Drow τ) ψ0 (bEnd N J)) (inner_cvec _ _ _ _ hβ0)
  have hmform : cvec (rhoE N J) (Drow τ) ψ0 (bEnd N J) = (1 / ⟪ψ0, bEnd N J⟫_ℝ) •
      (rhoE N J • Drow τ (bEnd N J) - (⟪ψ0, rhoE N J • Drow τ (bEnd N J)⟫_ℝ / ⟪ψ0, bEnd N J⟫_ℝ) • bEnd N J) := by
    rw [cvec, real_inner_smul_right, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1; field_simp
    · congr 1; field_simp
  -- the two relations
  have hsplit := inner_split hN (G2S4a.phi1 N J) (bvec N J) hbH
  rw [coordw_bvec hN hJ, ← hkd, real_inner_smul_right] at hsplit
  have hθinv : θ⁻¹ = ⟪coordw N (G2S4a.phi1 N J), bEnd N J⟫_ℝ +
      ⟪Qw N (G2S4a.phi1 N J), Qw N (bvec N J)⟫_ℝ / k := by
    rw [hθd, inv_div, hud, hsplit]; field_simp
  have horth0 := inner_split hN (G2S4a.phi1 N J) (uTil N J ty 0) (uTil_mem hN hJ ty 0)
  rw [uTil_orth, hcu, real_inner_smul_right] at horth0
  have horth : θ * ⟪coordw N (G2S4a.phi1 N J), rhoE N J • Drow τ (bEnd N J) - κ • bEnd N J⟫_ℝ =
      -⟪Qw N (G2S4a.phi1 N J), Qw N (uTil N J ty 0)⟫_ℝ := by linarith
  have hη : |⟪Qw N (G2S4a.phi1 N J), Qw N (bvec N J)⟫_ℝ / k| ≤ X1Qb := by rw [abs_div, abs_of_pos hk]; exact hQb
  rw [← hm, ← pp_smul, ← pp_sub, hcu, hmform]
  exact pp_end ψ0 _ _ _ hψ θ κ σ _ _ t R X1Qb X1Q hσ hB hβ hR ht ht1 hθinv hη hX1Qb horth
    (by rw [abs_neg]; exact hQu)

/-- the vertical model uaE, for x = ⟨φ_1, Th⟩⁻¹K^{1/2}(X - c)VK^{1/2}h, h = T^i b -/
theorem side_ver (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) (c : ℝ) (x : Lp ℝ 2 (mu3 N))
    (hx : x = (⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ)⁻¹ •
      Khalf N J (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J ((Top N J ^ i) (bvec N J)))))
    (hu : ⟪G2S4a.phi1 N J, (Top N J ^ i) (bvec N J)⟫_ℝ ≠ 0)
    (hM : (Mw N J).IsSymmetric) (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw N J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (KX CX CT C μ' : ℝ) (hKX : ∀ v, ‖MXw N J v‖ ≤ KX * ‖v‖) (hCX0 : 0 ≤ CX) (hCT0 : 0 ≤ CT)
    (hCX : ∀ p, p ∈ H4 N → ‖Qw N (TX N J p)‖ ≤ CX * ‖p‖) (hCT : ∀ p, p ∈ H4 N → ‖Qw N (Top N J p)‖ ≤ CT * ‖p‖)
    (hc : |c| ≤ C) (hl : 1 ≤ lam N J 1)
    (hμ' : ∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k| ≤ μ')
    (hμ00 : hM.eigenvalues finrank_euclideanSpace_fin 0 ≠ 0) :
    ‖G2Num.Eigen.perpPart (ψ 0) (coordw N x) - σ • uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)‖ ≤
      KX * (‖coordw N (G2S4a.phi1 N J) - σ • ψ 0‖ + ‖epsL N J EType.t i‖) +
        |(lam N J 1)⁻¹ - (hM.eigenvalues finrank_euclideanSpace_fin 0)⁻¹| * KX +
        CX * (‖Qw N (G2S4a.phi1 N J)‖ + ‖epsL N J EType.t i‖) +
        C * (μ' * (‖coordw N (G2S4a.phi1 N J) - σ • ψ 0‖ + ‖epsL N J EType.t i‖)) +
        C * (CT * (‖Qw N (G2S4a.phi1 N J)‖ + ‖epsL N J EType.t i‖)) := by
  set h := (Top N J ^ i) (bvec N J) with hhdef
  have hhH : h ∈ Hinv N := Top_pow_mem hN hJ i _ (bvec_mem hN hJ)
  have hl0 : lam N J 1 ≠ 0 := by linarith
  have hT : Top N J (G2S4a.phi1 N J) = lam N J 1 • G2S4a.phi1 N J := Top_dPhi hN hJ 0
  have hlam : ⟪G2S4a.phi1 N J, Top N J h⟫_ℝ = lam N J 1 * ⟪G2S4a.phi1 N J, h⟫_ℝ := by
    rw [← sa_inner _ (Top_isSelfAdjoint hN hJ), hT, real_inner_smul_left]
  have hKX0 : 0 ≤ KX := by
    have := hKX (ψ 0); rw [hon.1 0, mul_one] at this; exact (norm_nonneg _).trans this
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hc
  have hμ0 : 0 ≤ μ' := (abs_nonneg _).trans (hμ' 1 (by decide))
  obtain ⟨u, hud⟩ : ∃ u, u = ⟪G2S4a.phi1 N J, h⟫_ℝ := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hud]; exact hu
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
    have e : |u|⁻¹ * ‖Qw N h‖ = ‖Qw N (u⁻¹ • h)‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv]
    rw [e, hsplit, map_add]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _) (norm_Qw_le hN _))
  have hXQ : ‖u⁻¹ • coordw N (TX N J (Qw N h))‖ ≤ CX * (‖Qw N (G2S4a.phi1 N J)‖ + ‖epsL N J EType.t i‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, norm_coordw hN]
    have h1 := Pw_adj_le hN (TX N J) (TX_symm hN hJ) CX hCX h
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg u))
    have h3 := mul_le_mul_of_nonneg_left hQh hCX0
    nlinarith
  have hTQ : ‖u⁻¹ • coordw N (Top N J (Qw N h))‖ ≤ CT * (‖Qw N (G2S4a.phi1 N J)‖ + ‖epsL N J EType.t i‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, norm_coordw hN]
    have h1 := Pw_adj_le hN (Top N J) (fun a b => sa_inner _ (Top_isSelfAdjoint hN hJ) a b) CT hCT h
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg u))
    have h3 := mul_le_mul_of_nonneg_left hQh hCT0
    nlinarith
  have hli : |(lam N J 1)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_pos (by linarith)]; exact inv_le_one_of_one_le₀ hl
  have hm := pp_of_orth (ψ 0) (uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))
    (inner_uaE hμ00 (hon.1 0) (heig 0))
  rw [← hm, ← pp_smul, ← pp_sub, hx, ver_coord hN h hhH c (lam N J 1) hlam hu hl0, ← hud]
  refine (pp_ver (MXw N J) (Mw N J) hM ψ hon (hM.eigenvalues finrank_euclideanSpace_fin) heig (u⁻¹ • coordw N h)
    (u⁻¹ • coordw N (TX N J (Qw N h))) (u⁻¹ • coordw N (Top N J (Qw N h))) c (lam N J 1) σ KX μ' hKX hμ' hσ).trans ?_
  have a1 := mul_le_mul hli (mul_le_mul_of_nonneg_left hgs hKX0) (by positivity) (by norm_num)
  have a3 := mul_le_mul hli hXQ (norm_nonneg _) (by norm_num)
  have hcl : |c| * |(lam N J 1)⁻¹| ≤ C := by
    have := mul_le_mul hc hli (abs_nonneg _) hC0; linarith
  have a4 := mul_le_mul hcl (mul_le_mul_of_nonneg_left hgs hμ0) (by positivity) hC0
  have a5 := mul_le_mul hcl hTQ (norm_nonneg _) hC0
  linarith

theorem refl4_norm (w : EuclideanSpace ℝ (Fin 4)) : ‖refl4 w‖ = ‖w‖ := by
  have h : ‖refl4 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_refl4, refl4_refl4]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- the reflection: p P(flip x) - σ refl4 m and p P x - σ m have the same norm when refl4 ψ_1 = ψ_1 -/
theorem side_flip (hN : 2 ≤ N) (ψ0 m : EuclideanSpace ℝ (Fin 4)) (hr : refl4 ψ0 = ψ0) (x : Lp ℝ 2 (mu3 N)) (σ : ℝ) :
    ‖G2Num.Eigen.perpPart ψ0 (coordw N (flipL N x)) - σ • refl4 m‖ =
      ‖G2Num.Eigen.perpPart ψ0 (coordw N x) - σ • m‖ := by
  have hp : G2Num.Eigen.perpPart ψ0 (refl4 (coordw N x)) = refl4 (G2Num.Eigen.perpPart ψ0 (coordw N x)) := by
    unfold G2Num.Eigen.perpPart
    rw [refl4_sub, refl4_smul, hr, ← inner_refl4, hr]
  rw [coordw_flipL hN, hp, ← refl4_smul, ← refl4_sub, refl4_norm]

/-- **the combination**: F(0) ≥ ⟨m_L, m_R⟩ - (the model errors, the φ_1- and ψ_1-components, ε U², the cross terms) -/
theorem F0_combine (hN : 2 ≤ N) {J : ℝ} (φ : Fin 4 → Lp ℝ 2 (mu3 N)) (hon : Orthonormal ℝ φ)
    (hφH : ∀ j, φ j ∈ Hinv N) (hφ0 : φ 0 = G2S4a.phi1 N J) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ x, x ∈ H4 N → (1 - ε) * ‖x‖ ^ 2 ≤ ∑ j, ⟪φ j, x⟫_ℝ ^ 2) (X : ℝ)
    (hX : ∀ j : Fin 4, j ≠ 0 → ‖Qw N (φ j)‖ ≤ X) (ψ0 : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ0‖ = 1) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (u v : Lp ℝ 2 (mu3 N)) (hu : u ∈ Hinv N) (hv : v ∈ Hinv N)
    (hu1 : ⟪G2S4a.phi1 N J, u⟫_ℝ = 0) (hv1 : ⟪G2S4a.phi1 N J, v⟫_ℝ = 0) (mL mR : EuclideanSpace ℝ (Fin 4))
    (EL ER U Q t X1 : ℝ) (hEL : ‖G2Num.Eigen.perpPart ψ0 (coordw N u) - σ • mL‖ ≤ EL)
    (hER : ‖G2Num.Eigen.perpPart ψ0 (coordw N v) - σ • mR‖ ≤ ER) (hUu : ‖u‖ ≤ U) (hUv : ‖v‖ ≤ U)
    (hQu : ‖Qw N u‖ ≤ Q) (hQv : ‖Qw N v‖ ≤ Q) (ht : ‖coordw N (G2S4a.phi1 N J) - σ • ψ0‖ ≤ t)
    (hX1 : ‖Qw N (G2S4a.phi1 N J)‖ ≤ X1) :
    ⟪mL, mR⟫_ℝ - (EL * U + (U + EL) * ER + (X1 * Q + t * U) ^ 2 + (X1 * Q) ^ 2 + ε * U ^ 2 +
        2 * Real.sqrt 3 * X * U * Q + 3 * X ^ 2 * Q ^ 2) ≤
      ⟪φ 1, u⟫_ℝ * ⟪φ 1, v⟫_ℝ + ⟪φ 2, u⟫_ℝ * ⟪φ 2, v⟫_ℝ + ⟪φ 3, u⟫_ℝ * ⟪φ 3, v⟫_ℝ := by
  have hmain := F0_main hN φ hon hφH ε hε u v hu hv X hX
  rw [hφ0] at hmain
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 1 (by decide))
  have hX10 : 0 ≤ X1 := (norm_nonneg _).trans hX1
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQu
  have hU0 : 0 ≤ U := (norm_nonneg _).trans hUu
  have ht0 : 0 ≤ t := (norm_nonneg _).trans ht
  have hEL0 : 0 ≤ EL := (norm_nonneg _).trans hEL
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcu : ‖coordw N u‖ ≤ U := by rw [norm_coordw hN]; exact (norm_Pw_le hN u).trans hUu
  have hcv : ‖coordw N v‖ ≤ U := by rw [norm_coordw hN]; exact (norm_Pw_le hN v).trans hUv
  -- the φ_1- and ψ_1-components
  have hφw : ∀ w : Lp ℝ 2 (mu3 N), w ∈ Hinv N → ⟪G2S4a.phi1 N J, w⟫_ℝ = 0 → ‖Qw N w‖ ≤ Q →
      |⟪coordw N (G2S4a.phi1 N J), coordw N w⟫_ℝ| ≤ X1 * Q := by
    intro w hw hw1 hQw
    have h := inner_split hN (G2S4a.phi1 N J) w hw
    rw [hw1] at h
    have e : ⟪coordw N (G2S4a.phi1 N J), coordw N w⟫_ℝ = -⟪Qw N (G2S4a.phi1 N J), Qw N w⟫_ℝ := by linarith
    rw [e, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hX1 hQw (norm_nonneg _) hX10)
  have hψw : ∀ w : Lp ℝ 2 (mu3 N), w ∈ Hinv N → ⟪G2S4a.phi1 N J, w⟫_ℝ = 0 → ‖Qw N w‖ ≤ Q → ‖coordw N w‖ ≤ U →
      |⟪ψ0, coordw N w⟫_ℝ| ≤ X1 * Q + t * U := by
    intro w hw hw1 hQw hcw
    have e : ⟪ψ0, coordw N w⟫_ℝ = σ * ⟪coordw N (G2S4a.phi1 N J), coordw N w⟫_ℝ -
        σ * ⟪coordw N (G2S4a.phi1 N J) - σ • ψ0, coordw N w⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left]; rcases hσ with rfl | rfl <;> ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, hσa, one_mul, one_mul]
    have := hφw w hw hw1 hQw
    have := (abs_real_inner_le_norm (coordw N (G2S4a.phi1 N J) - σ • ψ0) (coordw N w)).trans
      (mul_le_mul ht hcw (norm_nonneg _) ht0)
    linarith
  have a1 := hφw u hu hu1 hQu
  have a2 := hφw v hv hv1 hQv
  have b1 := hψw u hu hu1 hQu hcu
  have b2 := hψw v hv hv1 hQv hcv
  have hφp : -(X1 * Q) ^ 2 ≤ -(⟪coordw N (G2S4a.phi1 N J), coordw N u⟫_ℝ *
      ⟪coordw N (G2S4a.phi1 N J), coordw N v⟫_ℝ) := by
    have := abs_mul (⟪coordw N (G2S4a.phi1 N J), coordw N u⟫_ℝ) (⟪coordw N (G2S4a.phi1 N J), coordw N v⟫_ℝ)
    have := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have := le_abs_self (⟪coordw N (G2S4a.phi1 N J), coordw N u⟫_ℝ * ⟪coordw N (G2S4a.phi1 N J), coordw N v⟫_ℝ)
    have e : (X1 * Q) ^ 2 = X1 * Q * (X1 * Q) := by ring
    linarith
  have hψp : -(X1 * Q + t * U) ^ 2 ≤ ⟪ψ0, coordw N u⟫_ℝ * ⟪ψ0, coordw N v⟫_ℝ := by
    have := abs_mul (⟪ψ0, coordw N u⟫_ℝ) (⟪ψ0, coordw N v⟫_ℝ)
    have := mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
    have := neg_abs_le (⟪ψ0, coordw N u⟫_ℝ * ⟪ψ0, coordw N v⟫_ℝ)
    have e : (X1 * Q + t * U) ^ 2 = (X1 * Q + t * U) * (X1 * Q + t * U) := by ring
    linarith
  -- the projected parts against the models
  have hip := inner_pp ψ0 (coordw N u) (coordw N v) hψ
  have hpu : ‖G2Num.Eigen.perpPart ψ0 (coordw N u)‖ ≤ U := (norm_pp_le _ _ hψ).trans hcu
  have hpv : ‖G2Num.Eigen.perpPart ψ0 (coordw N v)‖ ≤ U := (norm_pp_le _ _ hψ).trans hcv
  have hmL : ‖mL‖ ≤ U + EL := by
    have h1 : ‖σ • mL‖ = ‖mL‖ := by rw [norm_smul, Real.norm_eq_abs, hσa, one_mul]
    have := norm_sub_norm_le (σ • mL) (G2Num.Eigen.perpPart ψ0 (coordw N u))
    rw [norm_sub_rev] at this
    linarith
  have hpm : ⟪mL, mR⟫_ℝ - (EL * U + (U + EL) * ER) ≤
      ⟪G2Num.Eigen.perpPart ψ0 (coordw N u), G2Num.Eigen.perpPart ψ0 (coordw N v)⟫_ℝ := by
    have e : ⟪G2Num.Eigen.perpPart ψ0 (coordw N u), G2Num.Eigen.perpPart ψ0 (coordw N v)⟫_ℝ - ⟪mL, mR⟫_ℝ =
        ⟪G2Num.Eigen.perpPart ψ0 (coordw N u) - σ • mL, G2Num.Eigen.perpPart ψ0 (coordw N v)⟫_ℝ +
          σ * ⟪mL, G2Num.Eigen.perpPart ψ0 (coordw N v) - σ • mR⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rcases hσ with rfl | rfl <;> ring
    have c1 := (abs_real_inner_le_norm (G2Num.Eigen.perpPart ψ0 (coordw N u) - σ • mL)
      (G2Num.Eigen.perpPart ψ0 (coordw N v))).trans (mul_le_mul hEL hpv (norm_nonneg _) hEL0)
    have c2 := (abs_real_inner_le_norm mL (G2Num.Eigen.perpPart ψ0 (coordw N v) - σ • mR)).trans
      (mul_le_mul hmL hER (norm_nonneg _) (by linarith))
    have c3 : |σ * ⟪mL, G2Num.Eigen.perpPart ψ0 (coordw N v) - σ • mR⟫_ℝ| =
        |⟪mL, G2Num.Eigen.perpPart ψ0 (coordw N v) - σ • mR⟫_ℝ| := by rw [abs_mul, hσa, one_mul]
    have d1 := neg_abs_le ⟪G2Num.Eigen.perpPart ψ0 (coordw N u) - σ • mL, G2Num.Eigen.perpPart ψ0 (coordw N v)⟫_ℝ
    have d2 := neg_abs_le (σ * ⟪mL, G2Num.Eigen.perpPart ψ0 (coordw N v) - σ • mR⟫_ℝ)
    linarith
  -- the remaining terms of F0_main
  have hs : ‖coordw N u + coordw N v‖ ^ 2 ≤ (2 * U) ^ 2 := by
    have := (norm_add_le (coordw N u) (coordw N v)).trans (by linarith : ‖coordw N u‖ + ‖coordw N v‖ ≤ 2 * U)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have e1 : ε / 4 * ‖coordw N u + coordw N v‖ ^ 2 ≤ ε * U ^ 2 :=
    (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ ε / 4)).trans_eq (by ring)
  have e2 : Real.sqrt 3 * X * (‖coordw N u‖ * ‖Qw N v‖ + ‖Qw N u‖ * ‖coordw N v‖) ≤ 2 * Real.sqrt 3 * X * U * Q := by
    have f1 := mul_le_mul hcu hQv (norm_nonneg _) hU0
    have f2 := mul_le_mul hQu hcv (norm_nonneg _) hQ0
    have hs3 : 0 ≤ Real.sqrt 3 * X := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add f1 f2) hs3
    linarith
  have e3 : 3 * X ^ 2 * (‖Qw N u‖ * ‖Qw N v‖) ≤ 3 * X ^ 2 * Q ^ 2 := by
    have := mul_le_mul hQu hQv (norm_nonneg _) hQ0
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * X ^ 2)
    linarith
  linarith

end G2S1W
